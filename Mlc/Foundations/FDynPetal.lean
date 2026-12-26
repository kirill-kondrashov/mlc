import Mlc.Foundations.FRiemLog
import Mlc.Foundations.FDynRays

/-!
# A parabolic cycle attracts the orbit of the critical value

Let `f_c^N(z) = z` with the multiplier `1`: `f_c^N(z + u) = z + u + u^{k+1} A(u)`, `A(0) ≠ 0`, `k ≥ 1`. The attracting directions are the `k` numbers `v`
with `k v^k A(0) = -1`.

* `exists_petal`: on the image of a half plane `Re w > R` under `petal`, `w ↦ z + v w^{-1/k}`, the map `f_c^N` is conjugate to `w ↦ w + 1 + o(1)`.
* **`exists_iterate_mem_petal`: the orbit of `c` enters every petal** (Leau and Fatou). Otherwise the inverse branches of all `f_c^m` along the petal
  exist and are bounded, and Cauchy's inequality in the half plane contradicts the slow growth of the derivative of `w ↦ w + 1 + o(1)`. The Fatou coordinate,
  the theorem of Koebe and Montel's theorem are not used.
* **`exists_connected_value`**: `c` is joined to a point of the cycle by a connected set of points whose orbits converge to the cycle.
* **`parabolic_same_cycle`**: two parabolic points are on one cycle.
* **`parabolic_order`**: if `z` has the exact period `n` and the multiplier is a primitive `q`-th root of unity, there are exactly `q` petals at `z`:
  `f_c^{nq}(z + u) - z - u` has a zero of order `q + 1`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-! ## The orbit of `c` enters every petal -/

lemma isOpen_halfPlane (R : ℝ) : IsOpen {w : ℂ | R < w.re} := isOpen_lt continuous_const Complex.continuous_re

lemma le_norm_iterate {B : ℝ} (hB : 1 + ‖c‖ ≤ B) (m : ℕ) {x : ℂ} (hx : B < ‖x‖) : B < ‖(fc c)^[m] x‖ := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [Function.iterate_succ_apply', fc_eq]
    set y := (fc c)^[m] x
    have h1 : ‖y‖ ^ 2 - ‖c‖ ≤ ‖y ^ 2 + c‖ := by
      have := norm_sub_le (y ^ 2 + c) c
      rw [add_sub_cancel_right, norm_pow] at this; linarith
    nlinarith [norm_nonneg c]

/-- `h` is a holomorphic branch of `f^{-m} ∘ ψ` on the half plane `Re w > R`, and its image meets the image of `f^k ∘ ψ`. -/
structure PetalBranch (c : ℂ) (ψ : ℂ → ℂ) (R : ℝ) (m k : ℕ) (h : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ h {w | R < w.re}
  eq : ∀ w : ℂ, R < w.re → (fc c)^[m] (h w) = ψ w
  meet : ∃ x w₀ : ℂ, R < x.re ∧ R < w₀.re ∧ h x = (fc c)^[k] (ψ w₀)

/-- If no branch along the orbit of `ψ(w₀)` takes the value `c`, every point of this orbit is on a holomorphic inverse branch. -/
lemma exists_branch_of_forall_not_mem {ψ : ℂ → ℂ} {R : ℝ} (hψ : DifferentiableOn ℂ ψ {w | R < w.re})
    (hno : ∀ (m k : ℕ) (h : ℂ → ℂ), PetalBranch c ψ R m k h → ∀ w : ℂ, R < w.re → h w ≠ c) (m k : ℕ) {x y w₀ : ℂ} (hx : R < x.re)
    (hw₀ : R < w₀.re) (hyk : y = (fc c)^[k] (ψ w₀)) (hy : (fc c)^[m] y = ψ x) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h {w | R < w.re} ∧ h x = y ∧ ∀ w : ℂ, R < w.re → (fc c)^[m] (h w) = ψ w := by
  induction m generalizing y k with
  | zero => exact ⟨ψ, hψ, hy.symm, fun w _ => rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hy
    obtain ⟨h, hd, hhx, hh⟩ := ih (k + 1) (by rw [hyk, Function.iterate_succ_apply']) hy
    have hsc : IsSimplyConnected {w : ℂ | R < w.re} := MLC.Foundations.Riem.isSimplyConnected_of_convex (convex_halfSpace_re_gt R) ⟨x, hx⟩
    obtain ⟨Q, hQd, hQ⟩ := MLC.Foundations.Riem.exists_sqrt_of_isSimplyConnected (isOpen_halfPlane R) hsc (hd.sub_const c)
      fun w hw e =>
        hno m (k + 1) h ⟨hd, hh, x, w₀, hx, hw₀, by rw [hhx, hyk, Function.iterate_succ_apply']⟩ w hw (sub_eq_zero.1 e)
    have h1 : ∀ w : ℂ, R < w.re → Q w ^ 2 = h w - c := fun w hw => hQ w hw
    have h2 : (Q x - y) * (Q x + y) = 0 := by
      have := h1 x hx
      rw [hhx, fc_eq] at this
      linear_combination this
    rcases mul_eq_zero.1 h2 with e | e
    · exact ⟨Q, hQd, sub_eq_zero.1 e, fun w hw => by
        rw [Function.iterate_succ_apply, fc_eq, h1 w hw, sub_add_cancel, hh w hw]⟩
    · exact ⟨fun w => -Q w, hQd.neg, by linear_combination -e, fun w hw => by
        rw [Function.iterate_succ_apply, fc_eq, neg_sq, h1 w hw, sub_add_cancel, hh w hw]⟩

/-- **A branch along the petal takes the value `c`.** `ψ` is a bounded holomorphic map of the half plane `Re w > R` that conjugates `f^N` to a map
`g(w) = w + 1 + u(w)`, `|u| ≤ 1/8`. -/
theorem exists_petalBranch_eq {N : ℕ} {ψ g : ℂ → ℂ} {R B : ℝ} (hψ : DifferentiableOn ℂ ψ {w | R < w.re}) (hψ' : ∀ w : ℂ, R < w.re → deriv ψ w ≠ 0)
    (hB : ∀ w : ℂ, R < w.re → ‖ψ w‖ ≤ B) (hg : DifferentiableOn ℂ g {w | R < w.re}) (hg1 : ∀ w : ℂ, R < w.re → ‖g w - w - 1‖ ≤ 1 / 8)
    (hconj : ∀ w : ℂ, R < w.re → (fc c)^[N] (ψ w) = ψ (g w)) :
    ∃ (m k : ℕ) (h : ℂ → ℂ) (w : ℂ), PetalBranch c ψ R m k h ∧ R < w.re ∧ h w = c := by
  by_contra hcon
  have hno : ∀ (m k : ℕ) (h : ℂ → ℂ), PetalBranch c ψ R m k h → ∀ w : ℂ, R < w.re → h w ≠ c := fun m k h H w hw e =>
    hcon ⟨m, k, h, w, H, hw, e⟩
  have hHo := isOpen_halfPlane R
  have hre : ∀ w : ℂ, R < w.re → w.re + 3 / 4 ≤ (g w).re := fun w hw => by
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hg1 w hw))).1
    simp only [sub_re, one_re] at h1; linarith
  set w₀ : ℂ := ((R + 1 : ℝ) : ℂ) with hw₀
  have hw₀R : R < w₀.re := by rw [hw₀, ofReal_re]; linarith
  -- the orbit of `w₀`
  have horb : ∀ j : ℕ, R + 1 + 3 / 4 * j ≤ (g^[j] w₀).re := fun j => by
    induction j with
    | zero => simp [hw₀]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := hre _ (show R < (g^[j] w₀).re by have : (0 : ℝ) ≤ j := j.cast_nonneg
                                               linarith)
      push_cast; linarith
  have hin : ∀ j : ℕ, R < (g^[j] w₀).re := fun j => by have := horb j; have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
  -- Cauchy's inequality in the half plane
  have hcauchy : ∀ {h : ℂ → ℂ} {M : ℝ}, DifferentiableOn ℂ h {w | R < w.re} → (∀ w : ℂ, R < w.re → ‖h w‖ ≤ M) → ∀ w : ℂ, R < w.re →
      ‖deriv h w‖ * (w.re - R) ≤ 2 * M := fun {h M} hd hM w hw => by
    have hr : 0 < (w.re - R) / 2 := by linarith
    have hsub : closedBall w ((w.re - R) / 2) ⊆ {w | R < w.re} := fun y hy => by
      have h1 := (abs_le.1 ((Complex.abs_re_le_norm (y - w)).trans (mem_closedBall_iff_norm.1 hy))).1
      show R < y.re
      rw [sub_re] at h1; linarith
    have h2 := norm_deriv_le_of_forall_mem_sphere_norm_le hr (hd.diffContOnCl_ball hsub) fun y hy => hM y (hsub (sphere_subset_closedBall hy))
    rw [le_div_iff₀ hr] at h2; linarith
  -- the derivative of `g^j` grows at most like the square root of the distance
  have hgat : ∀ w : ℂ, R < w.re → HasDerivAt g (deriv g w) w := fun w hw => (hg.differentiableAt (hHo.mem_nhds hw)).hasDerivAt
  have hgd : ∀ w : ℂ, R < w.re → ‖deriv g w - 1‖ * (w.re - R) ≤ 1 / 4 := fun w hw => by
    have h1 := hcauchy (h := fun w => g w - w - 1) ((hg.sub differentiableOn_id).sub_const 1) hg1 w hw
    have h2 : HasDerivAt (fun w => g w - w - 1) (deriv g w - 1) w := ((hgat w hw).sub (hasDerivAt_id' w)).sub_const 1
    rw [h2.deriv] at h1
    linarith
  have hgj : ∀ j : ℕ, ∃ p : ℂ, HasDerivAt g^[j] p w₀ ∧ ‖p‖ ^ 2 ≤ (g^[j] w₀).re - R := fun j => by
    induction j with
    | zero => exact ⟨1, hasDerivAt_id _, by simp [hw₀]⟩
    | succ j ih =>
      obtain ⟨p, hp, hp2⟩ := ih
      set w := g^[j] w₀ with hw
      refine ⟨deriv g w * p, by rw [Function.iterate_succ']; exact (hgat w (hin j)).comp w₀ hp, ?_⟩
      rw [Function.iterate_succ_apply', ← hw, norm_mul, mul_pow]
      have h1 := hre w (hin j)
      have h2 := hgd w (hin j)
      have h3 : 1 ≤ w.re - R := by have := horb j; have : (0 : ℝ) ≤ j := j.cast_nonneg; rw [← hw] at *; linarith
      have h4 : ‖deriv g w‖ ≤ ‖deriv g w - 1‖ + 1 := by
        have := norm_add_le (deriv g w - 1) 1
        rwa [sub_add_cancel, norm_one] at this
      set d := w.re - R with hd
      have h5 : ‖deriv g w‖ * d ≤ d + 1 / 4 := by nlinarith
      have h6 : (‖deriv g w‖ * d) ^ 2 ≤ (d + 1 / 4) ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
      have h7 : ‖deriv g w‖ ^ 2 * ‖p‖ ^ 2 ≤ ‖deriv g w‖ ^ 2 * d := mul_le_mul_of_nonneg_left hp2 (sq_nonneg _)
      have h8 : ‖deriv g w‖ ^ 2 * d ≤ d + 3 / 4 := by
        refine le_of_mul_le_mul_right ?_ (by linarith : 0 < d)
        nlinarith
      linarith
  -- the inverse branches along the orbit
  have hit : ∀ j : ℕ, ∀ w : ℂ, R < w.re → R < (g^[j] w).re ∧ (fc c)^[N * j] (ψ w) = ψ (g^[j] w) := fun j => by
    induction j with
    | zero => exact fun w hw => ⟨hw, rfl⟩
    | succ j ih =>
      intro w hw
      have h1 := ih w hw
      rw [Function.iterate_succ_apply', mul_add, mul_one, add_comm, Function.iterate_add_apply, h1.2, hconj _ h1.1]
      exact ⟨by linarith [hre _ h1.1], rfl⟩
  set B' := max B (1 + ‖c‖) with hB'
  have hB'0 : 0 < B' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hbound : ∀ j : ℕ, ‖deriv ψ w₀‖ ^ 2 * ((g^[j] w₀).re - R) ≤ (2 * B') ^ 2 := fun j => by
    obtain ⟨p, hp, hp2⟩ := hgj j
    set x := g^[j] w₀ with hx
    obtain ⟨h, hhd, hhx, hh⟩ := exists_branch_of_forall_not_mem hψ hno (N * j) 0 (hin j) hw₀R rfl (hit j w₀ hw₀R).2
    have hhB : ∀ w : ℂ, R < w.re → ‖h w‖ ≤ B' := fun w hw => by
      by_contra h1
      have h2 := le_norm_iterate (le_max_right B (1 + ‖c‖)) (N * j) (not_le.1 h1)
      rw [hh w hw] at h2
      exact absurd ((hB w hw).trans (le_max_left _ _)) (not_le.2 h2)
    have h1 := hcauchy hhd hhB x (hin j)
    have hψx : HasDerivAt ψ (deriv ψ x) x := (hψ.differentiableAt (hHo.mem_nhds (hin j))).hasDerivAt
    have hψ0 : HasDerivAt ψ (deriv ψ w₀) w₀ := (hψ.differentiableAt (hHo.mem_nhds hw₀R)).hasDerivAt
    have hf : HasDerivAt ((fc c)^[N * j]) (deriv ((fc c)^[N * j]) (ψ w₀)) (ψ w₀) := (differentiable_iterate_fc c _ _).hasDerivAt
    have e1 : deriv ((fc c)^[N * j]) (ψ w₀) * deriv h x = deriv ψ x := by
      have h2 : HasDerivAt h (deriv h x) x := (hhd.differentiableAt (hHo.mem_nhds (hin j))).hasDerivAt
      rw [show ψ w₀ = h x from hhx.symm] at hf ⊢
      exact (hf.comp x h2).unique (hψx.congr_of_eventuallyEq (by filter_upwards [hHo.mem_nhds (hin j)] with w hw using hh w hw))
    have e2 : deriv ((fc c)^[N * j]) (ψ w₀) * deriv ψ w₀ = deriv ψ x * p :=
      (hf.comp w₀ hψ0).unique ((HasDerivAt.comp w₀ hψx hp).congr_of_eventuallyEq
        (by filter_upwards [hHo.mem_nhds hw₀R] with w hw using (hit j w hw).2))
    have h0 : deriv ((fc c)^[N * j]) (ψ w₀) ≠ 0 := fun e => hψ' x (hin j) (by rw [← e1, e, zero_mul])
    have e3 : deriv ψ w₀ = deriv h x * p := mul_left_cancel₀ h0 (by rw [e2, ← e1]; ring)
    have hd : 0 < x.re - R := sub_pos.2 (hin j)
    rw [e3, norm_mul, mul_pow]
    calc ‖deriv h x‖ ^ 2 * ‖p‖ ^ 2 * (x.re - R) ≤ ‖deriv h x‖ ^ 2 * (x.re - R) * (x.re - R) := by gcongr
      _ = (‖deriv h x‖ * (x.re - R)) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 2
  have hpos : 0 < ‖deriv ψ w₀‖ ^ 2 := by have := norm_pos_iff.2 (hψ' w₀ hw₀R); positivity
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * ((2 * B') ^ 2 / ‖deriv ψ w₀‖ ^ 2))
  have h1 := hbound j
  rw [← le_div_iff₀' hpos] at h1
  have h2 := horb j
  have h3 : (0 : ℝ) ≤ j := j.cast_nonneg
  linarith

/-- **The orbit of `c` enters a petal** (Leau and Fatou). -/
theorem exists_iterate_mem_petal {N : ℕ} {ψ g : ℂ → ℂ} {R B : ℝ} (hψ : DifferentiableOn ℂ ψ {w | R < w.re}) (hψ' : ∀ w : ℂ, R < w.re → deriv ψ w ≠ 0)
    (hB : ∀ w : ℂ, R < w.re → ‖ψ w‖ ≤ B) (hg : DifferentiableOn ℂ g {w | R < w.re}) (hg1 : ∀ w : ℂ, R < w.re → ‖g w - w - 1‖ ≤ 1 / 8)
    (hconj : ∀ w : ℂ, R < w.re → (fc c)^[N] (ψ w) = ψ (g w)) : ∃ (i : ℕ) (w : ℂ), R < w.re ∧ (fc c)^[i] c = ψ w := by
  obtain ⟨m, k, h, w, H, hw, e⟩ := exists_petalBranch_eq hψ hψ' hB hg hg1 hconj
  exact ⟨m, w, hw, by rw [← H.eq w hw, e]⟩

/-! ## Petals -/

/-- The parametrization of a petal: `w ↦ z₀ + v w^{-1/k}` on a half plane. -/
def petal (z₀ v : ℂ) (k : ℕ) (w : ℂ) : ℂ := z₀ + v * (w ^ (k⁻¹ : ℂ))⁻¹

lemma tendsto_inv_comap_re : Tendsto (fun w : ℂ => w⁻¹) (comap Complex.re atTop) (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.2
    ((tendsto_atTop_mono Complex.re_le_norm tendsto_comap : Tendsto (fun w : ℂ => ‖w‖) _ atTop).inv_tendsto_atTop.congr fun w => by simp)

lemma petal_pow (v : ℂ) {k : ℕ} (hk : 1 ≤ k) (w : ℂ) : (v * (w ^ (k⁻¹ : ℂ))⁻¹) ^ k = v ^ k * w⁻¹ := by
  rw [mul_pow, inv_pow, Complex.cpow_nat_inv_pow w (by omega)]

lemma tendsto_petal (z₀ v : ℂ) {k : ℕ} (hk : 1 ≤ k) : Tendsto (petal z₀ v k) (comap Complex.re atTop) (𝓝 z₀) := by
  have h0 : Tendsto (fun w : ℂ => v * (w ^ (k⁻¹ : ℂ))⁻¹) (comap Complex.re atTop) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have h1 : Tendsto (fun w : ℂ => ‖v * (w ^ (k⁻¹ : ℂ))⁻¹‖ ^ k) (comap Complex.re atTop) (𝓝 0) := by
      have h2 := (tendsto_inv_comap_re.const_mul (v ^ k)).norm
      rw [mul_zero, norm_zero] at h2
      exact h2.congr fun w => by rw [← petal_pow v hk, norm_pow]
    have h3 := h1.rpow_const (p := (k : ℝ)⁻¹) (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity)] at h3
    exact h3.congr fun w => Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega)
  have h1 := h0.const_add z₀
  rw [add_zero] at h1; exact h1

/-- Petals of different directions are disjoint. -/
lemma petal_dir_eq {z₀ v v' w w' : ℂ} {k : ℕ} (hk : 1 ≤ k) (hv : v ≠ 0) (hvv : v ^ k = v' ^ k) (hw : 0 < w.re)
    (h : petal z₀ v k w = petal z₀ v' k w') : v = v' := by
  have h1 : v * (w ^ (k⁻¹ : ℂ))⁻¹ = v' * (w' ^ (k⁻¹ : ℂ))⁻¹ := add_left_cancel h
  have h2 := congrArg (· ^ k) h1
  simp only [petal_pow _ hk] at h2
  rw [← hvv] at h2
  have h3 : w = w' := inv_injective (mul_left_cancel₀ (pow_ne_zero k hv) h2)
  have hw0 : w ≠ 0 := fun e => by simp [e] at hw
  subst h3
  refine mul_right_cancel₀ (inv_ne_zero ?_) h1
  rw [Complex.cpow_ne_zero_iff_of_exponent_ne_zero (inv_ne_zero (by exact_mod_cast (by omega : k ≠ 0)))]; exact hw0

lemma hasDerivAt_petal (z₀ : ℂ) {v w : ℂ} (hv : v ≠ 0) {k : ℕ} (hk : 1 ≤ k) (hw : 0 < w.re) : ∃ d ≠ 0, HasDerivAt (petal z₀ v k) d w := by
  have hk0 : (k : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (by omega : k ≠ 0))
  have hw0 : w ≠ 0 := fun e => by simp [e] at hw
  have hp : ∀ a : ℂ, w ^ a ≠ 0 := fun a => by rw [Complex.cpow_def_of_ne_zero hw0]; exact Complex.exp_ne_zero _
  have h1 := (((((hasDerivAt_id' w).cpow_const (c := (k⁻¹ : ℂ)) (Or.inl hw)).fun_inv (hp _)).const_mul v).const_add z₀)
  refine ⟨_, ?_, h1⟩
  exact mul_ne_zero hv (div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hk0 (hp _)) one_ne_zero)) (pow_ne_zero 2 (hp _)))

/-- **Petals.** Let `G(z₀ + u) = z₀ + u + u^{k+1} A(u)` near `z₀`, `A(0) ≠ 0`, and let `v` be an attracting direction, normalized by `k v^k A(0) = -1`.
On a half plane `G` is conjugate to `w ↦ w + 1 + o(1)`. -/
theorem exists_petal {G A : ℂ → ℂ} {z₀ v : ℂ} {k : ℕ} (hk : 1 ≤ k) (hA : AnalyticAt ℂ A 0)
    (hG : ∀ᶠ u in 𝓝 0, G (z₀ + u) = z₀ + u + u ^ (k + 1) * A u) (hv : k * v ^ k * A 0 = -1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ℂ → ℂ) (R₀ : ℝ), 0 < R₀ ∧ DifferentiableOn ℂ g {w | R₀ < w.re} ∧
      ∀ w : ℂ, R₀ < w.re → ‖g w - w - 1‖ ≤ ε ∧ G (petal z₀ v k w) = petal z₀ v k (g w) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hkn : k ≠ 0 := by omega
  -- `(1 + s)^{-k} = 1 + s D(s)`
  set D : ℂ → ℂ := dslope (fun s : ℂ => ((1 + s) ^ k)⁻¹) 0 with hD
  have hder : HasDerivAt (fun s : ℂ => ((1 + s) ^ k)⁻¹) (-k) 0 := by
    have h1 : HasDerivAt (fun s : ℂ => (1 + s) ^ k) (k * (1 + 0) ^ (k - 1) * 1) 0 := ((hasDerivAt_id' (0 : ℂ)).const_add 1).pow k
    have h2 := h1.fun_inv (by simp)
    simpa using h2
  have hD0 : D 0 = -k := by rw [hD, dslope_same, hder.deriv]
  have hDc : ContinuousAt D 0 := continuousAt_dslope_same.2 hder.differentiableAt
  have hDs : ∀ s : ℂ, ((1 + s) ^ k)⁻¹ = 1 + s * D s := fun s => by
    have := sub_smul_dslope (fun s : ℂ => ((1 + s) ^ k)⁻¹) 0 s
    simp only [sub_zero, smul_eq_mul, add_zero, one_pow, inv_one] at this
    rw [hD, this]; ring
  set U : ℂ → ℂ := fun w => v * (w ^ (k⁻¹ : ℂ))⁻¹ with hU
  have hUk : ∀ w : ℂ, U w ^ k = v ^ k * w⁻¹ := fun w => by rw [hU, mul_pow, inv_pow, Complex.cpow_nat_inv_pow w hkn]
  set σ : ℂ → ℂ := fun w => U w ^ k * A (U w) with hσ
  set g : ℂ → ℂ := fun w => w * ((1 + σ w) ^ k)⁻¹ with hg
  set l : Filter ℂ := comap Complex.re atTop with hl
  have hinv : Tendsto (fun w : ℂ => w⁻¹) l (𝓝 0) := tendsto_inv_comap_re
  have hU0 : Tendsto U l (𝓝 0) := (tendsto_petal 0 v hk).congr fun w => zero_add _
  have hAU : Tendsto (fun w => A (U w)) l (𝓝 (A 0)) := hA.continuousAt.tendsto.comp hU0
  have hσ0 : Tendsto σ l (𝓝 0) := by
    have := ((hinv.const_mul (v ^ k)).mul hAU)
    rw [mul_zero, zero_mul] at this
    exact this.congr fun w => by show _ = U w ^ k * A (U w); rw [hUk]
  have hpos : ∀ᶠ w in l, 0 < w.re := tendsto_comap.eventually_gt_atTop 0
  have hg1 : Tendsto (fun w => g w - w - 1) l (𝓝 0) := by
    have h1 : Tendsto (fun w => v ^ k * A (U w) * D (σ w) - 1) l (𝓝 (v ^ k * A 0 * -k - 1)) := by
      rw [← hD0]; exact ((hAU.const_mul _).mul (hDc.tendsto.comp hσ0)).sub_const 1
    rw [show v ^ k * A 0 * -k - 1 = 0 by linear_combination -hv] at h1
    refine h1.congr' ?_
    filter_upwards [hpos] with w hw
    have hw0 : w ≠ 0 := fun e => by simp [e] at hw
    simp only [hg]; rw [hDs]; simp only [hσ]; rw [hUk]; field_simp; ring
  have hslit : ∀ᶠ s : ℂ in 𝓝 0, 1 + s ∈ slitPlane ∧ |(1 + s).arg| < π / (2 * k) := by
    have h1 : ContinuousAt (fun s : ℂ => |(1 + s).arg|) 0 := by
      refine ContinuousAt.abs (ContinuousAt.comp (g := arg) ?_ (by fun_prop))
      rw [add_zero]; exact Complex.continuousAt_arg one_mem_slitPlane
    refine (ContinuousAt.eventually_mem (f := fun s : ℂ => 1 + s) (by fun_prop) (isOpen_slitPlane.mem_nhds (by simp))).and
      (h1.eventually_lt continuousAt_const (by simp; positivity))
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, ∀ w : ℂ, R₁ ≤ w.re → 0 < w.re ∧ ‖g w - w - 1‖ ≤ ε ∧ (1 + σ w ∈ slitPlane ∧ |(1 + σ w).arg| < π / (2 * k)) ∧
      G (z₀ + U w) = z₀ + U w + U w ^ (k + 1) * A (U w) ∧ DifferentiableAt ℂ A (U w) := by
    have h1 : ∀ᶠ w in l, ‖g w - w - 1‖ ≤ ε := ((tendsto_zero_iff_norm_tendsto_zero.1 hg1).eventually_lt_const hε).mono fun _ h => h.le
    have h2 := hpos.and (h1.and ((hσ0.eventually hslit).and ((hU0.eventually hG).and
      (hU0.eventually (hA.eventually_analyticAt.mono fun _ h => h.differentiableAt)))))
    obtain ⟨t, ht, hts⟩ := Filter.mem_comap.1 h2
    obtain ⟨R₁, hR₁⟩ := mem_atTop_sets.1 ht
    exact ⟨R₁, fun w hw => hts (hR₁ _ hw)⟩
  refine ⟨g, max R₁ 1, by positivity, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨h1, -, ⟨h3, -⟩, -, h5⟩ := hR₁ w ((le_max_left _ _).trans (le_of_lt hw))
    have hws : w ∈ slitPlane := Or.inl h1
    have hw0 : w ^ (k⁻¹ : ℂ) ≠ 0 := by rw [Complex.cpow_ne_zero_iff_of_exponent_ne_zero (inv_ne_zero hk0)]; exact slitPlane_ne_zero hws
    have hUd : DifferentiableAt ℂ U w := ((differentiableAt_id.cpow_const hws).inv hw0).const_mul v
    have hσd : DifferentiableAt ℂ σ w := (hUd.pow k).mul (h5.comp w hUd)
    exact (differentiableAt_id.mul (((hσd.const_add 1).pow k).inv (pow_ne_zero k (slitPlane_ne_zero h3)))).differentiableWithinAt
  · obtain ⟨h1, h2, ⟨h3, h3'⟩, h4, -⟩ := hR₁ w ((le_max_left _ _).trans hw.le)
    refine ⟨h2, ?_⟩
    have hs0 := slitPlane_ne_zero h3
    have hws : w ∈ slitPlane := Or.inl h1
    show G (z₀ + U w) = z₀ + v * (g w ^ (k⁻¹ : ℂ))⁻¹
    -- the principal branches agree
    have harg := abs_lt.1 h3'
    have hkp : (0 : ℝ) < k := by positivity
    have hkarg : |k * (1 + σ w).arg| < π / 2 := by
      rw [abs_mul, abs_of_pos hkp]
      calc (k : ℝ) * |(1 + σ w).arg| < k * (π / (2 * k)) := by gcongr
        _ = π / 2 := by field_simp
    have hwarg := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
    have hkarg' := abs_lt.1 hkarg
    have hlog : g w = exp (log w - k * log (1 + σ w)) := by
      rw [Complex.exp_sub, Complex.exp_log (slitPlane_ne_zero hws), Complex.exp_nat_mul, Complex.exp_log hs0]; rfl
    have him : (log w - k * log (1 + σ w)).im = w.arg - k * (1 + σ w).arg := by simp [Complex.log_im]
    have hlog' : log (g w) = log w - k * log (1 + σ w) := by
      rw [hlog, Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith)]
    have hgw0 : g w ≠ 0 := by rw [hlog]; exact Complex.exp_ne_zero _
    have hroot : (g w ^ (k⁻¹ : ℂ))⁻¹ = (w ^ (k⁻¹ : ℂ))⁻¹ * (1 + σ w) := by
      rw [Complex.cpow_def_of_ne_zero hgw0, Complex.cpow_def_of_ne_zero (slitPlane_ne_zero hws), hlog', ← Complex.exp_neg, ← Complex.exp_neg]
      rw [show -((log w - k * log (1 + σ w)) * (k : ℂ)⁻¹) = -(log w * (k : ℂ)⁻¹) + log (1 + σ w) by field_simp; ring, Complex.exp_add, Complex.exp_log hs0]
    rw [h4, hroot]
    simp only [hσ, hU]; ring

/-! ## The number of petals -/

/-- The points `f^{i + Nj}(c)` are in the petal of the direction `v` at `z`, and tend to `z`. -/
def EntersPetal (c z v : ℂ) (k N i : ℕ) : Prop := (∀ j : ℕ, ∃ w : ℂ, 0 < w.re ∧ (fc c)^[i + N * j] c = petal z v k w) ∧
  Tendsto (fun j : ℕ => (fc c)^[i + N * j] c) atTop (𝓝 z)

/-- The data of `exists_petalBranch_eq` for the petal of the direction `v`, and the orbits in the petal tend to `z`. -/
lemma exists_petal_data {z v : ℂ} {N k : ℕ} {A : ℂ → ℂ} (hk : 1 ≤ k) (hA : AnalyticAt ℂ A 0)
    (hG : ∀ᶠ u in 𝓝 0, (fc c)^[N] (z + u) = z + u + u ^ (k + 1) * A u) (hv : k * v ^ k * A 0 = -1) :
    ∃ R : ℝ, 1 ≤ R ∧ DifferentiableOn ℂ (petal z v k) {w | R < w.re} ∧
      (∀ w : ℂ, R < w.re → (∀ j : ℕ, ∃ w' : ℂ, 0 < w'.re ∧ (fc c)^[N * j] (petal z v k w) = petal z v k w') ∧
        Tendsto (fun j : ℕ => (fc c)^[N * j] (petal z v k w)) atTop (𝓝 z)) ∧
      ∃ (m l : ℕ) (h : ℂ → ℂ) (w : ℂ), PetalBranch c (petal z v k) R m l h ∧ R < w.re ∧ h w = c := by
  have hv0 : v ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hv; simp at hv
  obtain ⟨g, R₀, hR₀, hgd, hg⟩ := exists_petal hk hA hG hv (ε := 1 / 8) (by norm_num)
  set R := max R₀ 1 with hR
  have hle : ∀ w : ℂ, R < w.re → R₀ < w.re := fun w hw => (le_max_left _ _).trans_lt hw
  have h1w : ∀ w : ℂ, R < w.re → 1 < w.re := fun w hw => (le_max_right _ _).trans_lt hw
  have hdiff : ∀ w : ℂ, R < w.re → ∃ d ≠ 0, HasDerivAt (petal z v k) d w := fun w hw => hasDerivAt_petal z hv0 hk (hR₀.trans (hle w hw))
  have hψd : DifferentiableOn ℂ (petal z v k) {w | R < w.re} := fun w hw => (hdiff w hw).choose_spec.2.differentiableAt.differentiableWithinAt
  refine ⟨R, le_max_right _ _, hψd, fun w hw => ?_, exists_petalBranch_eq (c := c) (N := N) (ψ := petal z v k) (g := g) (R := R) (B := ‖z‖ + ‖v‖) hψd
    (fun w hw => by obtain ⟨d, h0, hd⟩ := hdiff w hw; rwa [hd.deriv])
    (fun w hw => by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      have h1 : 1 ≤ ‖w ^ (k⁻¹ : ℂ)‖ := by
        by_contra h2; push Not at h2
        have h3 := pow_lt_one₀ (norm_nonneg _) h2 (by omega : k ≠ 0)
        rw [← norm_pow, Complex.cpow_nat_inv_pow w (by omega)] at h3
        linarith [Complex.re_le_norm w, h1w w hw]
      rw [norm_mul, norm_inv]
      exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ h1))
    (hgd.mono fun w hw => hle w hw) (fun w hw => (hg w (hle w hw)).1) (fun w hw => (hg w (hle w hw)).2)⟩
  have key : ∀ j : ℕ, w.re + 3 / 4 * j ≤ (g^[j] w).re ∧ (fc c)^[N * j] (petal z v k w) = petal z v k (g^[j] w) := fun j => by
    induction j with
    | zero => exact ⟨by simp, rfl⟩
    | succ j ih =>
      have hj : (0 : ℝ) ≤ j := j.cast_nonneg
      have h2 := hg _ (hle (g^[j] w) (by linarith [ih.1]))
      have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2.1)).1
      simp only [sub_re, one_re] at h3
      rw [Function.iterate_succ_apply', show N * (j + 1) = N + N * j by ring, Function.iterate_add_apply, ih.2, h2.2]
      exact ⟨by push_cast; linarith [ih.1], rfl⟩
  refine ⟨fun j => ⟨_, ?_, (key j).2⟩, ?_⟩
  · have hj : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith [(key j).1, h1w w hw]
  · have h1 : Tendsto (fun j : ℕ => g^[j] w) atTop (comap Complex.re atTop) := by
      refine tendsto_comap_iff.2 (tendsto_atTop_mono (fun j => (key j).1) ?_)
      exact tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    exact ((tendsto_petal z v hk).comp h1).congr fun j => ((key j).2).symm

theorem exists_entersPetal {z v : ℂ} {N k : ℕ} {A : ℂ → ℂ} (hk : 1 ≤ k) (hA : AnalyticAt ℂ A 0)
    (hG : ∀ᶠ u in 𝓝 0, (fc c)^[N] (z + u) = z + u + u ^ (k + 1) * A u) (hv : k * v ^ k * A 0 = -1) : ∃ i, EntersPetal c z v k N i := by
  obtain ⟨R, -, -, H, m, l, h, w, B, hw, e⟩ := exists_petal_data hk hA hG hv
  have e1 : ∀ j, (fc c)^[m + N * j] c = (fc c)^[N * j] (petal z v k w) := fun j => by
    rw [add_comm, Function.iterate_add_apply]; congr 1; rw [← B.eq w hw, e]
  exact ⟨m, fun j => by rw [e1]; exact (H w hw).1 j, by simp only [e1]; exact (H w hw).2⟩

/-- Two parts of the orbit of `c` with the limits `z`, `z'`. -/
lemma iterate_eq_of_tendsto {z z' : ℂ} {N i i' : ℕ} (hN : 1 ≤ N) (h : Tendsto (fun j : ℕ => (fc c)^[i + N * j] c) atTop (𝓝 z))
    (h' : Tendsto (fun j : ℕ => (fc c)^[i' + N * j] c) atTop (𝓝 z')) : (fc c)^[i' + N * i - i] z = z' := by
  have hle : i ≤ N * i := Nat.le_mul_of_pos_left i hN
  have h1 := ((continuous_iterate_fc c (i' + N * i - i)).tendsto z).comp h
  have h2 := h'.comp (tendsto_add_atTop_nat i)
  refine tendsto_nhds_unique (h1.congr fun j => ?_) h2
  simp only [Function.comp_apply]
  rw [← Function.iterate_add_apply]; congr 1
  rw [mul_add]; omega

/-- The expansion at a fixed point with the multiplier `1`. -/
lemma exists_parabolic_expansion {z : ℂ} {N : ℕ} (hN : 1 ≤ N) (hz : (fc c)^[N] z = z) (h1 : deriv ((fc c)^[N]) z = 1) :
    ∃ (k : ℕ) (A : ℂ → ℂ), 1 ≤ k ∧ AnalyticAt ℂ A 0 ∧ A 0 ≠ 0 ∧ ∀ᶠ u in 𝓝 0, (fc c)^[N] (z + u) = z + u + u ^ (k + 1) * A u := by
  set F := (fc c)^[N] with hF
  have hFd : Differentiable ℂ F := differentiable_iterate_fc c N
  set f : ℂ → ℂ := fun u => F (z + u) - (z + u) with hf
  have hfd : Differentiable ℂ f := (hFd.comp (differentiable_id.const_add z)).sub (differentiable_id.const_add z)
  have hfa := hfd.analyticAt 0
  have hne : ¬∀ᶠ u in 𝓝 0, f u = 0 := fun h => by
    have h2 : f = fun _ => 0 := AnalyticOnNhd.eq_of_eventuallyEq (fun x _ => hfd.analyticAt x) (fun x _ => analyticAt_const) h
    have h3 : ∀ x, F x = x := fun x => by
      have := congrFun h2 (x - z)
      simp only [hf, add_sub_cancel] at this; exact sub_eq_zero.1 this
    have h4 : F (-1) = F 1 := by
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [hF, Function.iterate_succ_apply, Function.iterate_succ_apply, fc_eq, fc_eq]; norm_num
    rw [h3, h3] at h4; norm_num at h4
  obtain ⟨m, A, hA, hA0, h⟩ := hfa.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hne
  simp only [sub_zero, smul_eq_mul] at h
  have hf0 : f 0 = 0 := by simp [hf, hz]
  have hm0 : m ≠ 0 := by
    rintro rfl
    have := h.self_of_nhds
    rw [hf0, pow_zero, one_mul] at this; exact hA0 this.symm
  have hm1 : m ≠ 1 := by
    rintro rfl
    have h2 : HasDerivAt f (1 - 1) 0 := by
      have h3 : HasDerivAt F 1 (z + 0) := by rw [add_zero, ← h1]; exact (hFd z).hasDerivAt
      have h4 := (h3.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_add z)).sub ((hasDerivAt_id' (0 : ℂ)).const_add z)
      rwa [mul_one] at h4
    have h5 : HasDerivAt (fun u => u ^ 1 * A u) (1 * A 0 + 0 ^ 1 * deriv A 0) 0 := by
      have h6 := (hasDerivAt_id' (0 : ℂ)).fun_mul hA.differentiableAt.hasDerivAt
      simpa only [pow_one] using h6
    have h6 := h2.unique (h5.congr_of_eventuallyEq h)
    rw [pow_one, zero_mul, add_zero, one_mul, sub_self] at h6; exact hA0 h6.symm
  refine ⟨m - 1, A, by omega, hA, hA0, h.mono fun u hu => ?_⟩
  rw [show m - 1 + 1 = m by omega, ← hu]; simp only [hf]; ring

/-- The orbit of the critical value converges along an arithmetic progression to every parabolic point. -/
lemma tendsto_parabolic {y : ℂ} {N : ℕ} (hN : 1 ≤ N) (hy : (fc c)^[N] y = y) (hy1 : deriv ((fc c)^[N]) y = 1) :
    ∃ i, Tendsto (fun j : ℕ => (fc c)^[i + N * j] c) atTop (𝓝 y) := by
  obtain ⟨k, A, hk, hA, hA0, hG⟩ := exists_parabolic_expansion hN hy hy1
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (-(k * A 0)⁻¹) (by omega : 0 < k)
  obtain ⟨i, hi⟩ := exists_entersPetal (v := v) hk hA hG (by
    have : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [hv]; field_simp)
  exact ⟨i, hi.2⟩

/-- **The critical value and the cycle.** Let `f^N(y) = y` with the multiplier `1`. There is a connected set that contains `c` and has a point of the cycle
of `y` in its closure, such that the orbit of each of its points converges to the cycle along an arithmetic progression. -/
theorem exists_connected_value {y : ℂ} {N : ℕ} (hN : 1 ≤ N) (hy : (fc c)^[N] y = y) (hy1 : deriv ((fc c)^[N]) y = 1) :
    ∃ (H : Set ℂ) (i : ℕ), IsPreconnected H ∧ c ∈ H ∧ (fc c)^[i] y ∈ closure H ∧
      ∀ x ∈ H, ∃ j e : ℕ, Tendsto (fun t : ℕ => (fc c)^[j + N * t] x) atTop (𝓝 ((fc c)^[e] y)) := by
  obtain ⟨k, A, hk, hA, hA0, hG⟩ := exists_parabolic_expansion hN hy hy1
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (-(k * A 0)⁻¹) (by omega : 0 < k)
  obtain ⟨R, -, hψ, H, m, l, h, w, B, hw, e⟩ := exists_petal_data (c := c) (v := v) hk hA hG (by
    have : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [hv]; field_simp)
  obtain ⟨x, w₀, hx, hw₀, hxw⟩ := B.meet
  have hP : IsPreconnected {w : ℂ | R < w.re} := (convex_halfSpace_re_gt R).isPreconnected
  have hψ' : ContinuousOn (fun w => (fc c)^[l] (petal y v k w)) {w | R < w.re} := (continuous_iterate_fc c l).comp_continuousOn hψ.continuousOn
  refine ⟨h '' {w | R < w.re} ∪ (fun w => (fc c)^[l] (petal y v k w)) '' {w | R < w.re}, l,
    IsPreconnected.union (h x) ⟨x, hx, rfl⟩ ⟨w₀, hw₀, hxw.symm⟩ (hP.image _ B.diff.continuousOn) (hP.image _ hψ'), Or.inl ⟨w, hw, e⟩, ?_, ?_⟩
  · have h1 : Tendsto (fun j : ℕ => ((j : ℝ) : ℂ)) atTop (comap Complex.re atTop) :=
      tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 := (((continuous_iterate_fc c l).tendsto y).comp (tendsto_petal y v hk)).comp h1
    refine mem_closure_of_tendsto h2 ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop R] with j hj
    exact Or.inr ⟨((j : ℝ) : ℂ), by simpa using hj, rfl⟩
  · rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · refine ⟨m, 0, (H u hu).2.congr fun t => ?_⟩
      rw [add_comm, Function.iterate_add_apply, B.eq u hu]
    · refine ⟨0, l, (((continuous_iterate_fc c l).tendsto y).comp (H u hu).2).congr fun t => ?_⟩
      simp only [Function.comp_apply]
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; omega

/-- **Two parabolic points are on one cycle.** -/
theorem parabolic_same_cycle {z z' : ℂ} {N : ℕ} (hN : 1 ≤ N) (hz : (fc c)^[N] z = z) (h1 : deriv ((fc c)^[N]) z = 1)
    (hz' : (fc c)^[N] z' = z') (h1' : deriv ((fc c)^[N]) z' = 1) : ∃ e : ℕ, (fc c)^[e] z = z' := by
  obtain ⟨i, hi⟩ := tendsto_parabolic hN hz h1
  obtain ⟨i', hi'⟩ := tendsto_parabolic hN hz' h1'
  exact ⟨_, iterate_eq_of_tendsto hN hi hi'⟩

/-- There are at most `q` petals at a point of period `n = N / q`. -/
lemma petals_le {z : ℂ} {n q k : ℕ} {A : ℂ → ℂ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hk : 1 ≤ k) (hmin : Function.minimalPeriod (fc c) z = n)
    (hA : AnalyticAt ℂ A 0) (hA0 : A 0 ≠ 0) (hG : ∀ᶠ u in 𝓝 0, (fc c)^[n * q] (z + u) = z + u + u ^ (k + 1) * A u) : k ≤ q := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hN : 1 ≤ n * q := Nat.mul_pos hn hq
  set a : ℂ := -(k * A 0)⁻¹ with ha
  have ha0 : a ≠ 0 := neg_ne_zero.2 (inv_ne_zero (mul_ne_zero hk0 hA0))
  have hpr := Complex.isPrimitiveRoot_exp k (by omega)
  set V := (Polynomial.nthRoots k a).toFinset with hV
  have hVk : V.card = k := by
    rw [hV, Multiset.toFinset_card_of_nodup (hpr.nthRoots_nodup ha0), hpr.card_nthRoots,
      ite_eq_left (IsAlgClosed.exists_pow_nat_eq a (by omega))]
  have hVm : ∀ v ∈ V, v ^ k = a := fun v hv => (Polynomial.mem_nthRoots (by omega)).1 (Multiset.mem_toFinset.1 hv)
  have hex : ∀ v ∈ V, ∃ i, EntersPetal c z v k (n * q) i := fun v hv => exists_entersPetal hk hA hG (by rw [hVm v hv, ha]; field_simp)
  choose! i hi using hex
  have hmod : ∀ v ∈ V, ∀ v' ∈ V, i v % n = i v' % n := fun v hv v' hv' => by
    have h1 := iterate_eq_of_tendsto hN (hi v hv).2 (hi v' hv').2
    have h2 := Function.IsPeriodicPt.minimalPeriod_dvd (show Function.IsPeriodicPt (fc c) _ z from h1)
    rw [hmin] at h2
    have hle : i v ≤ n * q * i v := Nat.le_mul_of_pos_left _ hN
    have h3 := (Nat.modEq_iff_dvd' (by omega)).2 h2
    refine h3.trans ?_
    show (i v' + n * q * i v) % n = _
    rw [mul_assoc, Nat.add_mul_mod_self_left]
  rw [← hVk, ← Finset.card_range q]
  refine Finset.card_le_card_of_injOn (fun v => i v % (n * q) / n) (fun v _ => ?_) fun v hv v' hv' h => ?_
  · exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.div_lt_of_lt_mul (Nat.mod_lt _ hN)))
  · have h1 : i v % (n * q) = i v' % (n * q) := by
      have h2 : i v % (n * q) / n = i v' % (n * q) / n := h
      rw [← Nat.div_add_mod (i v % (n * q)) n, ← Nat.div_add_mod (i v' % (n * q)) n, h2, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod, hmod v hv v' hv']
    obtain ⟨w, hw, e⟩ := (hi v hv).1 (i v' / (n * q))
    obtain ⟨w', hw', e'⟩ := (hi v' hv').1 (i v / (n * q))
    refine petal_dir_eq hk (fun h0 => ha0 ?_) ((hVm v hv).trans (hVm v' hv').symm) hw (e.symm.trans (Eq.trans ?_ e'))
    · rw [← hVm v hv, h0, zero_pow (by omega)]
    · congr 1
      have h3 := Nat.div_add_mod (i v) (n * q)
      have h4 := Nat.div_add_mod (i v') (n * q)
      omega

/-- The set of attracting directions is invariant under the multiplier. -/
lemma multiplier_pow_eq_one {F G A : ℂ → ℂ} {z : ℂ} {k : ℕ} (hF : AnalyticAt ℂ F z) (hz : F z = z) (hA : ContinuousAt A 0) (hA0 : A 0 ≠ 0)
    (hl : deriv F z ≠ 0) (hG : ∀ᶠ u in 𝓝 0, G (z + u) = z + u + u ^ (k + 1) * A u) (hFG : ∀ x, F (G x) = G (F x)) : deriv F z ^ k = 1 := by
  set l := deriv F z with hldef
  set B : ℂ → ℂ := dslope (fun u => F (z + u)) 0 with hB
  have hd : HasDerivAt (fun u => F (z + u)) l 0 := by
    have h1 : HasDerivAt F l (z + 0) := by rw [add_zero]; exact hF.differentiableAt.hasDerivAt
    have h2 := h1.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_add z)
    rwa [mul_one] at h2
  have hB0 : B 0 = l := by rw [hB, dslope_same, hd.deriv]
  have hBc : ContinuousAt B 0 := continuousAt_dslope_same.2 hd.differentiableAt
  have hBF : ∀ u, F (z + u) = z + u * B u := fun u => by
    have := sub_smul_dslope (fun u => F (z + u)) 0 u
    simp only [sub_zero, smul_eq_mul, add_zero, hz] at this
    rw [hB, this]; ring
  have huB : Tendsto (fun u => u * B u) (𝓝 0) (𝓝 0) := by simpa using continuousAt_id.tendsto.mul hBc.tendsto
  have ht : Tendsto (fun u => (z + u + u ^ (k + 1) * A u, z + u)) (𝓝 0) (𝓝 (z, z)) := by
    have h1 : ContinuousAt (fun u => (z + u + u ^ (k + 1) * A u, z + u)) 0 := by fun_prop
    simpa [ContinuousAt] using h1
  have ho := (hF.hasStrictDerivAt.hasStrictFDerivAt.isLittleO.comp_tendsto ht).mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h1 := ho.tendsto_div_nhds_zero
  have h2 : Tendsto (fun u => (B u ^ (k + 1) * A (u * B u) - l * A u) / A u) (𝓝[≠] 0) (𝓝 ((l ^ (k + 1) * A 0 - l * A 0) / A 0)) := by
    have h3 : Tendsto (fun u => A (u * B u)) (𝓝 0) (𝓝 (A 0)) := hA.tendsto.comp huB
    rw [← hB0]
    exact ((((hBc.tendsto.pow (k + 1)).mul h3).sub (hA.tendsto.const_mul _)).div hA.tendsto hA0).mono_left nhdsWithin_le_nhds
  have h4 := tendsto_nhds_unique (h1.congr' ?_) h2
  · have h5 := (div_eq_zero_iff.1 h4.symm).resolve_right hA0
    have h6 : l * A 0 * (l ^ k - 1) = 0 := by linear_combination h5
    exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left (mul_ne_zero hl hA0))
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hG, nhdsWithin_le_nhds (huB.eventually hG),
      nhdsWithin_le_nhds (hA.eventually_ne hA0)] with u hu h3 h4 h5
    have hu : u ≠ 0 := hu
    have h6 := hFG (z + u)
    rw [h3, hBF u, h4] at h6
    simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, h6, hBF u]
    rw [show z + u * B u + (u * B u) ^ (k + 1) * A (u * B u) - (z + u * B u) - (z + u + u ^ (k + 1) * A u - (z + u)) * deriv F z =
      u ^ (k + 1) * (B u ^ (k + 1) * A (u * B u) - l * A u) by rw [mul_pow, ← hldef]; ring, add_sub_cancel_left, mul_div_mul_left _ _ (pow_ne_zero _ hu)]

/-- **The number of petals is `q`**: `f_c^{nq}(z + u) - z - u` has a zero of order `q + 1`. -/
theorem parabolic_order {z : ℂ} {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hmin : Function.minimalPeriod (fc c) z = n)
    (hroot : IsPrimitiveRoot (deriv ((fc c)^[n]) z) q) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ A 0 ≠ 0 ∧ ∀ᶠ u in 𝓝 0, (fc c)^[n * q] (z + u) = z + u + u ^ (q + 1) * A u := by
  have hz : (fc c)^[n] z = z := by rw [← hmin]; exact Function.iterate_minimalPeriod
  have hzN : (fc c)^[n * q] z = z := by rw [Function.iterate_mul]; exact Function.iterate_fixed hz q
  have hd : deriv ((fc c)^[n * q]) z = 1 := by
    rw [Function.iterate_mul, (HasDerivAt.iterate _ (differentiable_iterate_fc c n _).hasDerivAt hz q).deriv, hroot.pow_eq_one]
  obtain ⟨k, A, hk, hA, hA0, hG⟩ := exists_parabolic_expansion (Nat.mul_pos hn hq) hzN hd
  have h1 := petals_le hn hq hk hmin hA hA0 hG
  have h2 := multiplier_pow_eq_one ((differentiable_iterate_fc c n).analyticAt z) hz hA.continuousAt hA0 (hroot.ne_zero (by omega)) hG
    fun x => by rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
  obtain rfl : k = q := le_antisymm h1 (Nat.le_of_dvd hk (hroot.dvd_of_pow_eq_one _ h2))
  exact ⟨A, hA, hA0, hG⟩

end

end MLC.Quadratic
