import Mlc.Foundations.FDynRepelling
import Mlc.Research.MisiurewiczGood

/-!
# Every repelling periodic point is the landing point of a periodic ray

Let `c ∈ M` and let `z` be a repelling periodic point of `f_c`. **There is a periodic dynamical ray that lands at `z`**
(`exists_ray_lands_of_repelling`; Douady, Yoccoz). So if the critical value `c` falls on a repelling cycle, a rational ray lands at `c`, and Lemma T
holds at `c` **without a hypothesis on rays** (`nonempty_parameterRealization_of_falls_repelling`).

Proof of the landing. Let `E(u) = ψ(e^u)` on `Re u > 0`. The recurrent path `γ` from `w` to `g^m(w)` (`exists_recurrent_path`) lifts by `E` to a path `L`
with `2^Q L(1) = L(0) + 2πij`, `Q = qm`. Let `A` be the contraction `u ↦ (u + 2πij)/2^Q`; its fixed point is `2πiθ`, `θ = j/(2^Q - 1)`. By
uniqueness of lifts `E(A^n(L(t))) = g^{mn}(γ(t))` (`lift_eq`), which tends to `z`. The functions `E ∘ A^n` are bounded on strips, so by Montel's
theorem and the identity theorem `E(A^n(u)) → z` for every `u`. For `u = 2πiθ + 1` these points are on the ray `θ`, which lands.
No hyperbolic metric and no linearization are used.
-/

open Complex Filter Topology Set Metric
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

variable {c z : ℂ} {q : ℕ}

/-! ## The contraction in the logarithmic coordinate -/

/-- The `n`-th iterate of the contraction by `2^{-Q}` with the fixed point `2πiθ`. -/
def contrA (θ : ℝ) (Q n : ℕ) (u : ℂ) : ℂ := ((2 * π * θ : ℝ) : ℂ) * I + (u - ((2 * π * θ : ℝ) : ℂ) * I) / 2 ^ (Q * n)

lemma contrA_zero (θ : ℝ) (Q : ℕ) (u : ℂ) : contrA θ Q 0 u = u := by simp [contrA]

lemma contrA_re (θ : ℝ) (Q n : ℕ) (u : ℂ) : (contrA θ Q n u).re = u.re / 2 ^ (Q * n) := by
  have : (2 : ℂ) ^ (Q * n) = ((2 ^ (Q * n) : ℝ) : ℂ) := by push_cast; rfl
  rw [contrA, this, add_re, Complex.div_ofReal_re]; simp

lemma contrA_re_pos {θ : ℝ} {Q n : ℕ} {u : ℂ} (hu : 0 < u.re) : 0 < (contrA θ Q n u).re := by rw [contrA_re]; positivity

lemma differentiable_contrA (θ : ℝ) (Q n : ℕ) : Differentiable ℂ (contrA θ Q n) := by unfold contrA; fun_prop

lemma pow_mul_contrA {θ : ℝ} {Q : ℕ} {j : ℤ} (hθ : (2 : ℝ) ^ Q * θ = θ + j) (n : ℕ) (u : ℂ) :
    2 ^ Q * contrA θ Q (n + 1) u = contrA θ Q n u + j * (2 * π * I) := by
  have h : (2 : ℂ) ^ Q * θ = θ + j := by exact_mod_cast hθ
  unfold contrA
  rw [show Q * (n + 1) = Q * n + Q by ring, pow_add]
  have h1 : (2 : ℂ) ^ Q ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2 : (2 : ℂ) ^ (Q * n) ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  field_simp
  linear_combination (2 ^ (Q * n) * 2 * π * I) * h

lemma IsInvBottcher.iterate_exp {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) {u : ℂ} (hu : 0 < u.re) (Q : ℕ) :
    (fc c)^[Q] (ψ (exp u)) = ψ (exp (2 ^ Q * u)) := by
  have : 1 < ‖exp u‖ := by rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 hu
  rw [← h.sq_iterate this, ← Complex.exp_nat_mul]; push_cast; rfl

/-- `f^Q ∘ E ∘ A^{n+1} = E ∘ A^n`. -/
lemma IsInvBottcher.iterate_contrA {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) {θ : ℝ} {Q : ℕ} {j : ℤ} (hθ : (2 : ℝ) ^ Q * θ = θ + j) (n : ℕ)
    {u : ℂ} (hu : 0 < u.re) : (fc c)^[Q] (ψ (exp (contrA θ Q (n + 1) u))) = ψ (exp (contrA θ Q n u)) := by
  rw [h.iterate_exp (contrA_re_pos hu), pow_mul_contrA hθ, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma IsInvBottcher.differentiableOn_exp {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) : DifferentiableOn ℂ (fun u => ψ (exp u)) {u : ℂ | 0 < u.re} :=
  h.diff.comp Complex.differentiable_exp.differentiableOn fun u (hu : 0 < u.re) => by
    show 1 < ‖exp u‖; rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 hu

/-! ## The lift of the path -/

/-- A lift by an inverse branch is unique: `p = g^m ∘ s` on `[0, 1]` if this holds at `0` and `h^m ∘ p = s`. -/
lemma RepBranch.lift_unique {h g : ℂ → ℂ} {R κ : ℝ} (B : RepBranch h g z R κ) (hh : Continuous h) (m : ℕ) {p s : 𝕀 → ℂ}
    (hp : Continuous p) (hs : Continuous s) (hsD : ∀ t, s t ∈ ball z R) (h0 : p 0 = g^[m] (s 0)) (hps : ∀ t, h^[m] (p t) = s t) (t : 𝕀) :
    p t = g^[m] (s t) := by
  have hc : Continuous fun t => g^[m] (s t) := (B.continuousOn_iter m).comp_continuous hs hsD
  have hcl : IsClopen {t | p t = g^[m] (s t)} := by
    refine ⟨isClosed_eq hp hc, isOpen_iff_mem_nhds.2 fun t₀ (ht₀ : p t₀ = _) => ?_⟩
    have hev : ∀ i ∈ Finset.range (m + 1), ∀ᶠ t in 𝓝 t₀, h^[i] (p t) ∈ ball z R := by
      intro i hi
      refine ((hh.iterate i).comp hp).continuousAt.eventually_mem (isOpen_ball.mem_nhds ?_)
      obtain ⟨k, rfl⟩ : ∃ k, m = i + k := ⟨m - i, by have := Finset.mem_range.1 hi; omega⟩
      show h^[i] (p t₀) ∈ _
      rw [ht₀, Function.iterate_add_apply, B.right_iter (B.maps_iter (hsD t₀) k)]
      exact B.maps_iter (hsD t₀) k
    filter_upwards [(Filter.eventually_all_finset _).2 hev] with t ht
    show p t = _
    rw [← hps t, B.left_iter m fun i hi => ht i (Finset.mem_range.2 (by omega))]
  have := hcl.eq_univ ⟨0, h0⟩
  exact (this ▸ mem_univ t : t ∈ {t | p t = g^[m] (s t)})

/-- **Landing from a recurrent path.** -/
theorem RepBranch.exists_lands {g : ℂ → ℂ} {R κ : ℝ} (hc : c ∈ MandelbrotSet) (hq : 1 ≤ q) (B : RepBranch ((fc c)^[q]) g z R κ)
    {m : ℕ} (hm : 1 ≤ m) {w : ℂ} (γ : Path w (g^[m] w)) (hγ : ∀ t, γ t ∈ ball z R ∩ (K c)ᶜ) :
    ∃ θ : ℝ, (∃ j : ℤ, (2 : ℝ) ^ (q * m) * θ = θ + j) ∧ Lands c θ z := by
  have hψ := isInvBottcher_psiU hc
  have hgood := goodLog_choice c
  have hUc : Uc c = (K c)ᶜ := Uc_eq_compl_K hc
  have hOm : Omc c = {w : ℂ | 1 < ‖w‖} := Omc_eq_of_mem hc
  set Q := q * m with hQ
  have hQ1 : 1 ≤ Q := Nat.mul_pos hq hm
  have hfQ : (fc c)^[Q] = ((fc c)^[q])^[m] := Function.iterate_mul _ _ _
  have hγU : ∀ t, γ t ∈ Uc c := fun t => by rw [hUc]; exact (hγ t).2
  -- the logarithm of the path
  let Γ : C(𝕀, ℂ) := ⟨fun t => bottcherU c (LogChoice c) (γ t),
    (bottcherU_differentiableOn hgood.1.eq_log hgood.1.diff).continuousOn.comp_continuous γ.continuous hγU⟩
  have hΓ : ∀ t, ‖Γ t‖ = Real.exp (green_function c (γ t)) := fun t => norm_bottcherU hgood.1 (hγU t)
  have hGpos : ∀ t, 0 < green_function c (γ t) := fun t => (green_function_pos_iff_not_mem_K c _).2 (hγ t).2
  obtain ⟨L, hL⟩ := MLC.Foundations.Wind.exists_continuous_log Γ fun t => norm_pos_iff.1 (by rw [hΓ]; positivity)
  have hLre : ∀ t, 0 < (L t).re := fun t => by
    have := hΓ t
    rw [← hL t, Complex.norm_exp, Real.exp_eq_exp] at this
    rw [this]; exact hGpos t
  have hEL : ∀ t, psiU c (exp (L t)) = γ t := fun t => by
    rw [hL t]
    obtain ⟨v, hv, hve⟩ := hψ.surj (γ t) (hγ t).2
    show psiU c (bottcherU c (LogChoice c) (γ t)) = _
    rw [← hve, (psiU_mem (c := c) (by rw [hOm]; exact hv)).2]
  have hwD : w ∈ ball z R := by have := (hγ 0).1; rwa [γ.source] at this
  -- the angle
  obtain ⟨j, hj⟩ : ∃ j : ℤ, 2 ^ Q * L 1 = L 0 + j * (2 * π * I) := by
    refine Complex.exp_eq_exp_iff_exists_int.1 (hψ.inj ?_ ?_ ?_)
    · show 1 < ‖exp (2 ^ Q * L 1)‖
      have e : (2 : ℂ) ^ Q = ((2 ^ Q : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.norm_exp, Real.one_lt_exp_iff, e, Complex.re_ofReal_mul]; have := hLre 1; positivity
    · show 1 < ‖exp (L 0)‖
      rw [Complex.norm_exp, Real.one_lt_exp_iff]; exact hLre 0
    · rw [← hψ.iterate_exp (hLre 1), hEL, hEL, γ.source, γ.target, hfQ, B.right_iter hwD]
  have h2Q : (1 : ℝ) < 2 ^ Q := one_lt_pow₀ (by norm_num) (by omega)
  set θ : ℝ := j / (2 ^ Q - 1) with hθd
  have hθ : (2 : ℝ) ^ Q * θ = θ + j := by
    have : (2 : ℝ) ^ Q - 1 ≠ 0 := by linarith
    rw [hθd]; field_simp; ring
  have h2Qc : (2 : ℂ) ^ Q ≠ 0 := pow_ne_zero _ two_ne_zero
  have hstep : ∀ n u, contrA θ Q (n + 1) u = contrA θ Q n (contrA θ Q 1 u) := fun n u => by
    unfold contrA
    rw [show Q * (n + 1) = Q * 1 + Q * n by ring, pow_add, add_sub_cancel_left, div_div]
  have hA1 : contrA θ Q 1 (L 0) = L 1 := by
    have := pow_mul_contrA hθ 0 (L 0)
    rw [contrA_zero, ← hj] at this
    exact mul_left_cancel₀ h2Qc this
  -- the lift of the images of the path
  have hEc : ContinuousOn (fun u => psiU c (exp u)) {u : ℂ | 0 < u.re} := hψ.differentiableOn_exp.continuousOn
  have hlift : ∀ n t, psiU c (exp (contrA θ Q n (L t))) = g^[m * n] (γ t) := by
    intro n
    induction n with
    | zero => intro t; rw [contrA_zero, hEL]; rfl
    | succ n ih =>
      intro t
      rw [mul_add, mul_one, add_comm (m * n) m, Function.iterate_add_apply]
      refine B.lift_unique (continuous_iterate_fc c q) m (p := fun t => psiU c (exp (contrA θ Q (n + 1) (L t))))
        (s := fun t => g^[m * n] (γ t)) ?_ ?_ (fun t => B.maps_iter (hγ t).1 _) ?_ (fun t => ?_) t
      · exact hEc.comp_continuous ((differentiable_contrA θ Q (n + 1)).continuous.comp L.continuous) fun t => contrA_re_pos (hLre t)
      · exact (B.continuousOn_iter _).comp_continuous γ.continuous fun t => (hγ t).1
      · show psiU c (exp (contrA θ Q (n + 1) (L 0))) = _
        rw [hstep, hA1, ih 1, γ.target, γ.source, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
      · show ((fc c)^[q])^[m] (psiU c (exp (contrA θ Q (n + 1) (L t)))) = _
        rw [← hfQ, hψ.iterate_contrA hθ n (hLre t), ih t]
  have hmn : Tendsto (fun n => m * n) atTop atTop := tendsto_id.const_mul_atTop' (by omega)
  have hlimL : ∀ t, Tendsto (fun n => psiU c (exp (contrA θ Q n (L t)))) atTop (𝓝 z) := fun t => by
    simp only [hlift]; exact (B.tendsto_iter (hγ t).1).comp hmn
  -- Montel on a strip
  obtain ⟨M, hM⟩ := (isCompact_range L.continuous).isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_range_self 0))
  set U : Set ℂ := {u : ℂ | 0 < u.re} ∩ {u : ℂ | u.re < M + 2} with hU
  have hUo : IsOpen U := isOpen_rightHalf.inter (isOpen_lt Complex.continuous_re continuous_const)
  have hUc' : IsPreconnected U := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)).isPreconnected
  have hLU : ∀ t, L t ∈ U := fun t => ⟨hLre t, by
    show (L t).re < M + 2; linarith [Complex.re_le_norm (L t), hM _ (mem_range_self t)]⟩
  have hFd : ∀ n, DifferentiableOn ℂ (fun u => psiU c (exp (contrA θ Q n u))) U := fun n =>
    hψ.differentiableOn_exp.comp (differentiable_contrA θ Q n).differentiableOn fun u hu => contrA_re_pos hu.1
  have hFb : ∀ n, ∀ u ∈ U, ‖psiU c (exp (contrA θ Q n u))‖ ≤ max (48 * (1 + ‖c‖)) (Real.exp (M + 2) + 1) := fun n u hu => by
    refine norm_le_of_green_le c ?_
    have h1 : 0 < (contrA θ Q n u).re := contrA_re_pos hu.1
    rw [hψ.green _ (by rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 h1), Complex.norm_exp, Real.log_exp, contrA_re]
    exact (div_le_self (le_of_lt hu.1) (one_le_pow₀ (by norm_num))).trans (le_of_lt hu.2)
  set u₁ : ℂ := ((2 * π * θ : ℝ) : ℂ) * I + 1 with hu₁
  have hu₁re : u₁.re = 1 := by simp [hu₁]
  have hu₁U : u₁ ∈ U := ⟨by show 0 < u₁.re; rw [hu₁re]; norm_num, by show u₁.re < M + 2; rw [hu₁re]; linarith⟩
  have hne : L 0 ≠ L 1 := fun h => by
    have h1 := congrArg Complex.re hA1
    rw [contrA_re, ← h, mul_one, div_eq_iff (by positivity)] at h1
    nlinarith [hLre 0]
  have hlim : Tendsto (fun n => psiU c (exp (contrA θ Q n u₁))) atTop (𝓝 z) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨G, φ, hφ, hG, hGd⟩ := MLC.Foundations.Riem.montel_of_bounded hUo (fun n => hFd (ns n)) fun n => hFb (ns n)
    have hGL : ∀ v ∈ range L, G v = z := by
      rintro _ ⟨t, rfl⟩
      exact tendsto_nhds_unique (hG.tendsto_at (hLU t)) ((hlimL t).comp (hns.comp hφ.tendsto_atTop))
    have hacc : AccPt (L 0) (𝓟 (range L)) :=
      (isPreconnected_range L.continuous).preperfect_of_nontrivial ⟨L 0, mem_range_self 0, L 1, mem_range_self 1, hne⟩ _ (mem_range_self 0)
    have hEq : EqOn G (fun _ => z) U := (hGd.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hUc' (hLU 0)
      ((accPt_iff_frequently_nhdsNE.1 hacc).mono fun v hv => hGL v hv)
    refine ⟨φ, ?_⟩
    have := hG.tendsto_at hu₁U
    rwa [hEq hu₁U] at this
  -- the ray `θ`
  have hland : Lands c θ (lp c θ) := exists_lands_of_per (N := 0) hc hQ1 ⟨j, by simpa using hθ⟩
  have hseq : Tendsto (fun n : ℕ => (1 / 2 ^ Q : ℝ) ^ n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 ^ Q : ℝ)) (by positivity) ?_, Eventually.of_forall fun n => ?_⟩
    · rw [div_lt_one (by positivity)]; exact h2Q
    · show (0 : ℝ) < (1 / 2 ^ Q) ^ n; positivity
  have h1 := (tendsto_extRay_of_dynRay hland).comp hseq
  have h2 : lp c θ = z := by
    refine tendsto_nhds_unique (h1.congr fun n => ?_) hlim
    show psiU c _ = _
    congr 2
    have e : (((1 / 2 ^ Q : ℝ) ^ n : ℝ) : ℂ) = 1 / 2 ^ (Q * n) := by
      rw [pow_mul (2 : ℂ) Q n]; push_cast; simp only [one_div, inv_pow]
    rw [contrA, hu₁, add_sub_cancel_left, ← e]
  exact ⟨θ, ⟨j, hθ⟩, h2 ▸ hland⟩

/-- The period is not `0`, since the multiplier of the identity is `1`. -/
lemma one_le_of_repelling (hrep : 1 < ‖deriv ((fc c)^[q]) z‖) : 1 ≤ q := by
  rcases Nat.eq_zero_or_pos q with rfl | h
  · simp at hrep
  · exact h

/-- **Every repelling periodic point is the landing point of a periodic ray** (Douady, Yoccoz), for `c ∈ M`. -/
theorem exists_ray_lands_of_repelling (hc : c ∈ MandelbrotSet) (hz : (fc c)^[q] z = z) (hrep : 1 < ‖deriv ((fc c)^[q]) z‖) :
    ∃ (θ : ℝ) (m : ℕ), 1 ≤ m ∧ (∃ j : ℤ, (2 : ℝ) ^ m * θ = θ + j) ∧ Lands c θ z := by
  have hq := one_le_of_repelling hrep
  obtain ⟨g, R, κ, B, m, w, γ, hm, hγ⟩ := exists_recurrent_path hc hz hrep
  obtain ⟨θ, h1, h2⟩ := B.exists_lands hc hq hm γ hγ
  exact ⟨θ, q * m, Nat.mul_pos hq hm, h1, h2⟩

/-! ## The rays at the preimages, and Lemma T -/

/-- If a periodic ray lands at `f^k(x)`, a preperiodic ray lands at `x`. -/
theorem exists_lands_of_iterate (hc : c ∈ MandelbrotSet) {φ : ℝ} {p : ℕ} (hp : 1 ≤ p) {j : ℤ} (hj : (2 : ℝ) ^ p * φ = φ + j) (k : ℕ) :
    ∀ x : ℂ, Lands c φ ((fc c)^[k] x) → ∃ θ : ℝ, (∃ l : ℤ, (2 : ℝ) ^ k * θ = φ + l) ∧ Lands c θ x := by
  induction k with
  | zero => exact fun x hx => ⟨φ, ⟨0, by simp⟩, hx⟩
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply] at hx
    obtain ⟨θ, ⟨l, hl⟩, hθ⟩ := ih _ hx
    have e : (2 : ℝ) ^ (k + 1) * (θ / 2) = φ + l := by rw [← hl, pow_succ]; ring
    have h1 : Lands c (θ / 2) (lp c (θ / 2)) := exists_lands_of_per (N := k + 1) hc hp
      ⟨j + 2 ^ p * l - l, by rw [e]; push_cast; linear_combination hj⟩
    have h2 := h1.iterate hc 1
    rw [pow_one, mul_div_cancel₀ θ two_ne_zero, Function.iterate_one] at h2
    rcases fc_eq_fc_iff.1 (tendsto_nhds_unique h2 hθ) with h | h
    · exact ⟨θ / 2, ⟨l, e⟩, h ▸ h1⟩
    · refine ⟨θ / 2 + 1 / 2 + (0 : ℤ), ⟨l + 2 ^ k, ?_⟩, ?_⟩
      · push_cast; rw [add_zero, mul_add, e, pow_succ]; ring
      · have := h1.neg hc 0
        rwa [h, neg_neg] at this

/-- If the critical value falls on a repelling cycle, a rational ray lands at it. -/
theorem exists_rayAtValue_of_falls_repelling (hz : (fc c)^[q] z = z) (hrep : 1 < ‖deriv ((fc c)^[q]) z‖) {k : ℕ}
    (hk : (fc c)^[k] c = z) : ∃ (θ : ℝ) (p : ℕ), RayAtValue c θ k p := by
  have hq := one_le_of_repelling hrep
  have hM : c ∈ MandelbrotSet := mem_mandelbrot_of_falls (k := k) hq (by rw [hk, hz])
  obtain ⟨φ, p, hp, ⟨j, hj⟩, hφ⟩ := exists_ray_lands_of_repelling hM hz hrep
  obtain ⟨θ, ⟨l, hl⟩, hθ⟩ := exists_lands_of_iterate hM hp hj k c (by rw [hk]; exact hφ)
  refine ⟨θ, p, hM, hp, ⟨j + 2 ^ p * l - l, by rw [hl]; push_cast; linear_combination hj⟩, hθ, fun n hn h => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply, fc_zero_eq] at h
  exact iterate_ne_zero_of_repelling hq hz hk hrep i h

/-- **Lemma T at every Misiurewicz parameter**: if the critical value falls on a repelling cycle, Lemma T holds at `c`. There is no hypothesis on
rays. -/
theorem nonempty_parameterRealization_of_falls_repelling (hz : (fc c)^[q] z = z) (hrep : 1 < ‖deriv ((fc c)^[q]) z‖) {k : ℕ}
    (hk : (fc c)^[k] c = z) (b : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet c b) := by
  obtain ⟨θ, p, H⟩ := exists_rayAtValue_of_falls_repelling hz hrep hk
  exact H.nonempty_parameterRealization b

end

end MLC.Quadratic
