import Mlc.Research.BranchPointX1
import Mlc.Research.RootThirdCycle
import Mlc.Research.ExteriorItinerary

/-!
# The branch point `x₁` is not the root of the `1/3`-limb

Let `r₀` be the landing point of the parameter rays `1/7`, `2/7`, and `x₁` that of `9/56`, `11/56`, `15/56`.

* `not_lands_root`: the parameter ray `10/63` does not land at `r₀`: the dynamical ray `10/63` would land at a parabolic point, which is `α`
  (`eq_alpha_of_parabolic`), and all rays at `α` have the period `3`.
* `not_together_of_exterior`, `together_of_exterior`: for `c = R_ξ(r)` the continued rays `5/63`, `40/63` land together if `ξ ∈ (10/63, 9/56)`, and
  they do not if `ξ ∈ (1/7, 10/63)`.
* **`x1_ne_root`**: if the ray `9/56` lands at `r₀`, the wake `V` of the rays `1/7`, `9/56` contains the ray `10/63` with its landing point. Off this
  ray and a finite set `V` is connected, and there the property "the rays `5/63`, `40/63` land together" is open and closed; but it is
  different on the two sides of the ray.
* **`nonempty_parameterRealization_x1`**: Lemma T holds at `x₁`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c r₀ : ℂ}

/-- A periodic parameter ray of period dividing `6` that lands at the root `r₀` has its dynamical ray at the fixed point `α = (4r₀ - 1)/6`. -/
lemma lands_alpha_of_root (hr : 16 * r₀ ^ 2 + 4 * r₀ + 7 = 0) {θ : ℝ} {m : ℤ} (hm : (2 : ℝ) ^ 6 * θ = θ + m)
    (h : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 r₀)) : Lands r₀ θ ((4 * r₀ - 1) / 6) := by
  obtain ⟨z, hz, hfix, hd⟩ := rayAccum_periodic_parabolic (by norm_num) hm (mem_rayAccum_of_tendsto h)
  rwa [eq_alpha_of_parabolic hr hfix hd] at hz

/-- **The parameter ray `10/63` does not land at the root of the `1/3`-limb.** -/
theorem not_lands_root (hr : 16 * r₀ ^ 2 + 4 * r₀ + 7 = 0) (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r₀)) :
    ¬ Tendsto (paraRay (10 / 63)) (𝓝[>] 1) (𝓝 r₀) := by
  intro h
  have a := lands_alpha_of_root hr (θ := 1 / 7) (m := 9) (by norm_num) h₁
  have b := lands_alpha_of_root hr (θ := 10 / 63) (m := 10) (by norm_num) h
  have hα : (4 * r₀ - 1) / 6 ≠ 0 := fun e => by
    have : r₀ = 1 / 4 := by linear_combination 6 * e / 4
    rw [this] at hr; norm_num at hr
  have hcα : r₀ ≠ (4 * r₀ - 1) / 6 := fun e => by
    have : r₀ = -1 / 2 := by linear_combination 3 * e
    rw [this] at hr; norm_num at hr
  obtain ⟨n, hn⟩ := dynRay_periodic_landing_period (mem_mandelbrot_of_tendsto h₁) hα hcα
    (by rw [fc_eq]; linear_combination hr / 36) (θ₀ := 1 / 7) (q := 3) (by norm_num) (n₀ := 1)
    (by norm_num) (by push_cast; exact a) (φ := 10 / 63) (p := 6) (by norm_num) (m := 10) (by norm_num) (by push_cast; exact b)
  have h3 : ((9 * n : ℤ) : ℝ) = ((10 : ℤ) : ℝ) := by push_cast at hn ⊢; linarith
  have : 9 * n = 10 := by exact_mod_cast h3
  omega

/-! ## The cycle of the ray `5/63` -/

/-- The angles `5, 10, 20, 40, 17, 34` over `63`. -/
def cyc (i : ℕ) : ℝ := (![5, 10, 20, 40, 17, 34] : Fin 6 → ℝ) (Fin.ofNat 6 i) / 63

/-- The shifts of the angles into the half circle that contains `10/63`. -/
def cycK (i : ℕ) : ℝ := (![1 / 2, 0, 0, -(1 / 2), 0, 0] : Fin 6 → ℝ) (Fin.ofNat 6 i)

/-- The rays `5/63`, `40/63` land together. -/
def Tog (c : ℂ) : Prop := lp c (5 / 63) = lp c (40 / 63)

/-- What the parameters near `c₀ ∈ M` have in common: if no point of period dividing `6` is parabolic for `f_{c₀}`, the rays of the cycle
continue to all `c` near `c₀`, and they land together as for `c₀`. -/
theorem eventually_cycle {c₀ : ℂ} (hc₀ : c₀ ∈ MandelbrotSet) (hpar : c₀ ∉ {c : ℂ | ∃ z, (fc c)^[6] z = z ∧ deriv ((fc c)^[6]) z = 1}) :
    ∀ᶠ c in 𝓝 c₀, (c ∈ MandelbrotSet → (Tog c ↔ Tog c₀)) ∧ ∃ (E : ℕ → ℝ → ℂ) (w : ℕ → ℂ),
      (∀ j, ContRay c (cyc j) (E j) (w j)) ∧ (∀ j, fc c (w j) = w (j + 1)) ∧ (∀ j, w (j + 6) = w j) ∧
      1 < ‖deriv ((fc c)^[6]) (w 0)‖ ∧ (w 3 = w 0 ↔ Tog c₀) := by
  have hper : ∀ i < 6, ∃ m : ℤ, (2 : ℝ) ^ 6 * cyc i = cyc i + m := by
    intro i hi
    interval_cases i
    exacts [⟨5, by norm_num [cyc, Fin.ofNat]⟩, ⟨10, by norm_num [cyc, Fin.ofNat]⟩, ⟨20, by norm_num [cyc, Fin.ofNat]⟩,
      ⟨40, by norm_num [cyc, Fin.ofNat]⟩, ⟨17, by norm_num [cyc, Fin.ofNat]⟩, ⟨34, by norm_num [cyc, Fin.ofNat]⟩]
  have hland : ∀ i < 6, Lands c₀ (cyc i) (lp c₀ (cyc i)) ∧ 1 < ‖deriv ((fc c₀)^[6]) (lp c₀ (cyc i))‖ := by
    intro i hi
    obtain ⟨m, hm⟩ := hper i hi
    obtain ⟨z, hz, -, hrep⟩ := landing_repelling_of_not_parabolic hc₀ (by norm_num) hm hpar
    rw [Lands.lp_eq hz]; exact ⟨hz, hrep⟩
  have hdbl : ∀ i < 6, ∃ m : ℤ, cyc ((i + 1) % 6) = 2 * cyc i + m := by
    intro i hi
    interval_cases i
    exacts [⟨0, by norm_num [cyc, Fin.ofNat]⟩, ⟨0, by norm_num [cyc, Fin.ofNat]⟩, ⟨0, by norm_num [cyc, Fin.ofNat]⟩,
      ⟨-1, by norm_num [cyc, Fin.ofNat]⟩, ⟨0, by norm_num [cyc, Fin.ofNat]⟩, ⟨-1, by norm_num [cyc, Fin.ofNat]⟩]
  have hZ : ∀ i < 6, fc c₀ (lp c₀ (cyc i)) = lp c₀ (cyc ((i + 1) % 6)) := by
    intro i hi
    obtain ⟨m, hm⟩ := hdbl i hi
    exact (Lands.lp_eq (tendsto_dynRay_add_int m hm (tendsto_dynRay_double hc₀ (hland i hi).1))).symm
  have hcyc : ∀ j, cyc (j % 6) = cyc j := fun j => by simp [cyc, Fin.ofNat]
  have c0 : cyc 0 = 5 / 63 := by norm_num [cyc, Fin.ofNat]
  have c3 : cyc 3 = 40 / 63 := by norm_num [cyc, Fin.ofNat]
  have hM : ∀ᶠ c in 𝓝 c₀, c ∈ MandelbrotSet → (Tog c ↔ Tog c₀) := by
    have l0 := hland 0 (by norm_num)
    have l3 := hland 3 (by norm_num)
    rw [c0] at l0
    rw [c3] at l3
    have e0 : (2 : ℝ) ^ 6 * (5 / 63) = 5 / 63 + (5 : ℤ) := by norm_num
    have e3 : (2 : ℝ) ^ 6 * (40 / 63) = 40 / 63 + (40 : ℤ) := by norm_num
    obtain ⟨δ, hδ, H⟩ := landing_together_locally_constant hc₀ (by norm_num) e0 e3 l0.1 l3.1 l0.2 l3.2
    filter_upwards [ball_mem_nhds c₀ hδ] with c hc hcM
    exact H c hcM (mem_ball_iff_norm.1 hc) _ _ (exists_lands_of_per (N := 0) hcM (q := 6) (by norm_num) ⟨5, by norm_num⟩)
      (exists_lands_of_per (N := 0) hcM (q := 6) (by norm_num) ⟨40, by norm_num⟩)
  filter_upwards [hM, eventually_continued_cycle hc₀ (by norm_num) hper (fun i hi => (hland i hi).1) (fun i hi => (hland i hi).2) hZ]
    with c h1 ⟨E, w, H, hiff⟩
  have hmod : ∀ j, j % 6 < 6 := fun j => Nat.mod_lt _ (by norm_num)
  refine ⟨h1, fun j => E (j % 6), fun j => w (j % 6), fun j => ?_, fun j => ?_, fun j => by simp, (H 0 (by norm_num)).2.2.2.2.2.1, ?_⟩
  · obtain ⟨g1, g2, g3, g4, -⟩ := H _ (hmod j)
    exact ⟨g1, g2, by rw [← hcyc]; exact g3, g4⟩
  · show fc c (w (j % 6)) = w ((j + 1) % 6)
    rw [(H _ (hmod j)).2.2.2.2.2.2, Nat.mod_add_mod]
  · show w (3 % 6) = w (0 % 6) ↔ _
    rw [show 3 % 6 = 3 by norm_num, show 0 % 6 = 0 by norm_num, hiff 3 (by norm_num) 0 (by norm_num), c0, c3]
    exact eq_comm

/-- Between the parameter rays `10/63` and `9/56` the rays `5/63`, `40/63` have one itinerary. -/
lemma together_of_exterior {ξ r : ℝ} (hr : 1 < r) (hcξ : paraRay ξ r = c) (h1 : 10 / 63 < ξ) (h2 : ξ < 9 / 56) {E : ℕ → ℝ → ℂ} {w : ℕ → ℂ}
    (hE : ∀ j, ContRay c (cyc j) (E j) (w j)) (hw : ∀ j, fc c (w j) = w (j + 1)) (hw6 : ∀ j, w (j + 6) = w j)
    (hrep : 1 < ‖deriv ((fc c)^[6]) (w 0)‖) : w 3 = w 0 := by
  have hred : ∀ j, cyc j = cyc (j % 6) ∧ cycK j = cycK (j % 6) := fun j => by simp [cyc, cycK, Fin.ofNat]
  have hmod : ∀ j, j % 6 < 6 := fun j => Nat.mod_lt _ (by norm_num)
  refine landing_eq_of_itinerary hr hcξ (κ := cycK) (q := 3) hE (fun j => ?_) (fun j => ?_) hw (hw6 0) (fun j => ?_) hrep
  · rw [(hred j).2]
    have := hmod j
    interval_cases j % 6 <;> simp [cycK, Fin.ofNat]
  · rw [(hred j).1, (hred j).2]
    have := hmod j
    interval_cases j % 6 <;> simp only [cyc, cycK, Fin.ofNat] <;> norm_num <;> constructor <;> linarith
  · rw [(hred j).2, (hred (j + 3)).2]
    have := hmod j
    rw [Nat.add_mod]
    interval_cases j % 6 <;> simp [cycK, Fin.ofNat, sideSign]

/-- Between the parameter rays `1/7` and `10/63` the rays `5/63`, `40/63` are on different sides. -/
lemma not_together_of_exterior {ξ r : ℝ} (hr : 1 < r) (hcξ : paraRay ξ r = c) (h1 : 1 / 7 < ξ) (h2 : ξ < 10 / 63) {E : ℕ → ℝ → ℂ} {w : ℕ → ℂ}
    (hE : ∀ j, ContRay c (cyc j) (E j) (w j)) : w 3 ≠ w 0 := by
  have h0 := hE 0
  have h3 := hE 3
  rw [show cyc 0 = 5 / 63 by norm_num [cyc, Fin.ofNat]] at h0
  rw [show cyc 3 = 40 / 63 by norm_num [cyc, Fin.ofNat]] at h3
  exact (landing_ne_of_sides hr hcξ h0 h3 (κ := -(1 / 2)) (Or.inr rfl) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).symm

/-! ## The dichotomy -/

/-- The rays `5/63`, `40/63` land together, or `c` is an exterior parameter with an angle in `(a, b)`. -/
def TogOn (P : Prop → Prop) (a b : ℝ) (c : ℂ) : Prop := (c ∈ MandelbrotSet ∧ P (Tog c)) ∨ (c ∉ MandelbrotSet ∧ SideOut a b c)

lemma togOn_eventually_of_not_mem {P : Prop → Prop} {a b : ℝ} {c₀ : ℂ} (hc₀ : c₀ ∉ MandelbrotSet) (h : TogOn P a b c₀) :
    ∀ᶠ c in 𝓝 c₀, TogOn P a b c := by
  have hmem := (sideOut_iff hc₀).1 (h.resolve_left fun h => hc₀ h.1).2
  have hopen : MandelbrotSetᶜ ∈ 𝓝 c₀ := isClosed_mandelbrot.isOpen_compl.mem_nhds hc₀
  have hcont : ContinuousAt PhiMExt c₀ := phiMExt_differentiableOn.continuousOn.continuousAt hopen
  filter_upwards [hopen, hcont.eventually_mem ((isOpen_sector a b).mem_nhds hmem)] with c hc hc2
  exact Or.inr ⟨hc, (sideOut_iff hc).2 hc2⟩

/-- **The point `x₁` is not the root of the `1/3`-limb.** -/
theorem x1_ne_root (hr : 16 * r₀ ^ 2 + 4 * r₀ + 7 = 0) (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r₀))
    (h₂' : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r₀)) :
    ¬ Tendsto (paraRay (9 / 56)) (𝓝[>] 1) (𝓝 r₀) := by
  intro h₂
  have hrM := mem_mandelbrot_of_tendsto h₁
  set Ω := wake (1 / 7) (9 / 56) r₀ with hΩ
  -- the ray `10/63` and the auxiliary dyadic ray `5/32`
  obtain ⟨y, hy⟩ := exists_paraRay_landing_of_per (θ := 10 / 63) (N := 0) (q := 6) (by norm_num) ⟨10, by norm_num⟩
  obtain ⟨y₀, hy₀⟩ := exists_paraRay_landing_of_per (θ := 5 / 32) (N := 5) (q := 1) (by norm_num) ⟨5, by norm_num⟩
  have hyr : y ≠ r₀ := fun e => not_lands_root hr h₁ (e ▸ hy)
  have ht : (2 : ℝ) ^ 5 * (5 / 32) = ((5 : ℤ) : ℝ) := by norm_num
  have hy₀r : y₀ ≠ r₀ := fun e => ne_root_of_dyadic hr ht (e ▸ hy₀)
  have hyy : y ≠ y₀ := by
    intro e
    obtain ⟨z, -, hfix, hd⟩ := rayAccum_periodic_parabolic (θ := 10 / 63) (p := 6) (m := 10) (by norm_num) (by norm_num)
      (mem_rayAccum_of_tendsto hy)
    have hq : y ≠ 1 / 4 := by
      obtain ⟨⟨α, hα⟩, -⟩ := sideIn_sevenths_of_mem_wake hr h₁ h₂' (mem_mandelbrot_of_tendsto hy)
        (mem_wake_of_tendsto h₁ h₂' (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hy hyr)
      rintro rfl
      have h3 := hα.fixed
      rw [fc_eq] at h3
      have h4 : (α - 1 / 2) ^ 2 = 0 := by linear_combination h3
      have h5 : α = 1 / 2 := by linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 h4
      have h6 := hα.repelling
      rw [h5] at h6
      norm_num at h6
    obtain ⟨β, -, e₁, e₂⟩ := iterate_of_dyadic (e ▸ hq) ht hy₀
    have hi : IsIntegral ℤ y := by
      rw [e]
      exact isIntegral_of_iterate_eq (k := 5) (p := 1) le_rfl (by rw [Function.iterate_succ_apply', e₁, e₂])
    exact deriv_iterate_ne_one hi (by norm_num) hfix hd
  set S : Set ℂ := {c : ℂ | ∃ z, (fc c)^[6] z = z ∧ deriv ((fc c)^[6]) z = 1} with hS
  have hSf : S.Finite := finite_parabolic (by norm_num)
  have hsec : ∀ φ t : ℝ, 1 / 7 < φ → φ < 9 / 56 → 1 < t → paraRay φ t ∈ Ω := fun φ t ha hb ht =>
    paraSector_subset_wake (by norm_num) (by norm_num) hrM ⟨(φ, t), ⟨⟨ha, hb⟩, ht⟩, rfl⟩
  have hni : ∀ {φ θ : ℝ}, φ ≠ θ → φ < θ + 1 → θ < φ + 1 → ∀ k : ℤ, φ ≠ θ + k := by
    intro φ θ h0 h1 h2 k e
    have g1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
    have g2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 g1
    have := Int.cast_lt.1 g2
    obtain rfl : k = 0 := by omega
    exact h0 (by rw [e]; simp)
  have hV := isPreconnected_diff_two_paraRays (isOpen_wake h₁ h₂) isPreconnected_wake hy hy₀ (hni (by norm_num) (by norm_num) (by norm_num))
    hyy (fun t => hsec _ t (by norm_num) (by norm_num)) (fun t => hsec _ t (by norm_num) (by norm_num))
    (mem_wake_of_tendsto h₁ h₂ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hy hyr)
    (mem_wake_of_tendsto h₁ h₂ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hy₀ hy₀r)
    ⟨3 / 20, 2, by norm_num, hsec _ _ (by norm_num) (by norm_num) (by norm_num), hni (by norm_num) (by norm_num) (by norm_num),
      hni (by norm_num) (by norm_num) (by norm_num)⟩ hSf
  set V := Ω \ (rayWithLanding (paraRay (10 / 63)) y ∪ rayWithLanding (paraRay (5 / 32)) y₀ ∪ S) with hVdef
  -- the angles of the exterior parameters
  have hangle : ∀ {φ ξ s r : ℝ} {k : ℤ}, 1 < s → 1 < r → paraRay φ s = paraRay ξ r → 0 < φ → φ < 1 / 2 → 0 < ξ + k → ξ + k < 1 / 2 →
      φ = ξ + k := by
    intro φ ξ s r k hs hr' e a1 a2 b1 b2
    obtain ⟨-, n, hn⟩ := (paraRay_eq_iff' hs hr').1 e
    have g1 : ((-1 : ℤ) : ℝ) < ((n - k : ℤ) : ℝ) := by push_cast; linarith
    have g2 : ((n - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 g1
    have := Int.cast_lt.1 g2
    have : n = k := by omega
    rw [hn, this]
  have hout : ∀ {a b : ℝ} {c : ℂ}, SideOut a b c → 0 ≤ a → b ≤ 1 / 2 → ∃ φ s : ℝ, 1 < s ∧ paraRay φ s = c ∧ a < φ ∧ φ < b := by
    rintro a b c ⟨ξ, r, hr', hc, k, k1, k2⟩ - -
    exact ⟨ξ + k, r, hr', by rw [paraRay_add_int _ _ hr', hc], k1, k2⟩
  have hdisj : ∀ {φ φ' s s' : ℝ}, 1 < s → 1 < s' → paraRay φ s = paraRay φ' s' → 0 < φ → φ < 1 / 2 → 0 < φ' → φ' < 1 / 2 → φ = φ' := by
    intro φ φ' s s' hs hs' e a1 a2 b1 b2
    have := hangle (k := 0) hs hs' e a1 a2 (by simpa using b1) (by simpa using b2)
    simpa using this
  have hext : ∀ c ∈ V, c ∉ MandelbrotSet → ∃ φ s : ℝ, 1 < s ∧ paraRay φ s = c ∧ ((1 / 7 < φ ∧ φ < 10 / 63) ∨ (10 / 63 < φ ∧ φ < 9 / 56)) := by
    intro c hc hcM
    have hsc : c ∈ paraSector (1 / 7) (9 / 56) := by
      rw [← wake_diff_M h₁ h₂ (by norm_num) (by norm_num)]; exact ⟨hc.1, hcM⟩
    obtain ⟨⟨φ, s⟩, ⟨⟨a, b⟩, hs⟩, rfl⟩ := hsc
    rcases lt_trichotomy φ (10 / 63) with h | h | h
    · exact ⟨φ, s, hs, rfl, Or.inl ⟨a, h⟩⟩
    · exact (hc.2 (Or.inl (Or.inl (Or.inl ⟨s, hs, by rw [← h]⟩)))).elim
    · exact ⟨φ, s, hs, rfl, Or.inr ⟨h, b⟩⟩
  have hdich := preconnected_dichotomy hV (TogOn id (10 / 63) (9 / 56)) (TogOn Not (1 / 7) (10 / 63)) ?_ ?_ ?_ ?_
  · -- exterior points on both sides
    obtain ⟨t₁, ht₁, n₁⟩ := exists_paraRay_not_mem_finite (3 / 20) hSf
    obtain ⟨t₂, ht₂, n₂⟩ := exists_paraRay_not_mem_finite (51 / 320) hSf
    have hmem : ∀ {φ t : ℝ}, 1 < t → 1 / 7 < φ → φ < 9 / 56 → φ ≠ 10 / 63 → φ ≠ 5 / 32 → paraRay φ t ∉ S → paraRay φ t ∈ V := by
      intro φ t ht a b n1 n2 hnS
      refine ⟨hsec φ t a b ht, ?_⟩
      rintro (((⟨r', hr', hrr⟩ | hz) | (⟨r', hr', hrr⟩ | hz)) | hz)
      · exact paraRay_ne_of_angle ht hr' (hni n1 (by linarith) (by linarith)) hrr.symm
      · exact paraRay_mem ht (hz ▸ mem_mandelbrot_of_paraRay_tendsto hy)
      · exact paraRay_ne_of_angle ht hr' (hni n2 (by linarith) (by linarith)) hrr.symm
      · exact paraRay_mem ht (hz ▸ mem_mandelbrot_of_paraRay_tendsto hy₀)
      · exact hnS hz
    rcases hdich with h | h
    · obtain ⟨φ, s, hs, e, a, b⟩ := hout ((h _ (hmem ht₁ (by norm_num) (by norm_num) (by norm_num) (by norm_num) n₁)).resolve_left
        fun h => paraRay_mem ht₁ h.1).2 (by norm_num) (by norm_num)
      have := hdisj hs ht₁ e (by linarith) (by linarith) (by norm_num) (by norm_num)
      linarith
    · obtain ⟨φ, s, hs, e, a, b⟩ := hout ((h _ (hmem ht₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num) n₂)).resolve_left
        fun h => paraRay_mem ht₂ h.1).2 (by norm_num) (by norm_num)
      have := hdisj hs ht₂ e (by linarith) (by linarith) (by norm_num) (by norm_num)
      linarith
  · rintro c - ⟨h | h, h' | h'⟩
    · exact h'.2 h.2
    · exact h'.1 h.1
    · exact h.1 h'.1
    · obtain ⟨φ, s, hs, e, a, b⟩ := hout h.2 (by norm_num) (by norm_num)
      obtain ⟨φ', s', hs', e', a', b'⟩ := hout h'.2 (by norm_num) (by norm_num)
      have := hdisj hs hs' (e.trans e'.symm) (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
  · intro c hc
    by_cases hcM : c ∈ MandelbrotSet
    · by_cases h : Tog c
      · exact Or.inl (Or.inl ⟨hcM, h⟩)
      · exact Or.inr (Or.inl ⟨hcM, h⟩)
    · obtain ⟨φ, s, hs, e, ⟨a, b⟩ | ⟨a, b⟩⟩ := hext c hc hcM
      · exact Or.inr (Or.inr ⟨hcM, φ, s, hs, e, 0, by simpa using a, by simpa using b⟩)
      · exact Or.inl (Or.inr ⟨hcM, φ, s, hs, e, 0, by simpa using a, by simpa using b⟩)
  · intro c₀ hc hP
    suffices ∀ᶠ c in 𝓝 c₀, TogOn id (10 / 63) (9 / 56) c ∨ c ∉ V by
      obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff_ball.1 this
      exact ⟨δ, hδ, fun c' hc' h => (H c' (mem_ball_iff_norm.2 h)).resolve_right fun h => h hc'⟩
    by_cases hcM : c₀ ∈ MandelbrotSet
    · have hT : Tog c₀ := (hP.resolve_right fun h => h.1 hcM).2
      filter_upwards [eventually_cycle hcM fun h => hc.2 (Or.inr h)] with c ⟨h1, E, w, hE, hw, hw6, hrep, hiff⟩
      by_cases hcM' : c ∈ MandelbrotSet
      · exact Or.inl (Or.inl ⟨hcM', (h1 hcM').2 hT⟩)
      by_cases hcV : c ∈ V
      · obtain ⟨φ, s, hs, e, ⟨a, b⟩ | ⟨a, b⟩⟩ := hext c hcV hcM'
        · exact (not_together_of_exterior hs e a b hE (hiff.2 hT)).elim
        · exact Or.inl (Or.inr ⟨hcM', φ, s, hs, e, 0, by simpa using a, by simpa using b⟩)
      · exact Or.inr hcV
    · exact (togOn_eventually_of_not_mem hcM hP).mono fun _ h => Or.inl h
  · intro c₀ hc hP
    suffices ∀ᶠ c in 𝓝 c₀, TogOn Not (1 / 7) (10 / 63) c ∨ c ∉ V by
      obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff_ball.1 this
      exact ⟨δ, hδ, fun c' hc' h => (H c' (mem_ball_iff_norm.2 h)).resolve_right fun h => h hc'⟩
    by_cases hcM : c₀ ∈ MandelbrotSet
    · have hT : ¬ Tog c₀ := (hP.resolve_right fun h => h.1 hcM).2
      filter_upwards [eventually_cycle hcM fun h => hc.2 (Or.inr h)] with c ⟨h1, E, w, hE, hw, hw6, hrep, hiff⟩
      by_cases hcM' : c ∈ MandelbrotSet
      · exact Or.inl (Or.inl ⟨hcM', fun h => hT ((h1 hcM').1 h)⟩)
      by_cases hcV : c ∈ V
      · obtain ⟨φ, s, hs, e, ⟨a, b⟩ | ⟨a, b⟩⟩ := hext c hcV hcM'
        · exact Or.inl (Or.inr ⟨hcM', φ, s, hs, e, 0, by simpa using a, by simpa using b⟩)
        · exact (hT (hiff.1 (together_of_exterior hs e a b hE hw hw6 hrep))).elim
      · exact Or.inr hcV
    · exact (togOn_eventually_of_not_mem hcM hP).mono fun _ h => Or.inl h

/-! ## Lemma T at `x₁` -/

/-- The data at `x₁`: the parameter rays `9/56`, `11/56`, `15/56` land at one point, which is the tip `TipX1`. -/
theorem exists_x1 : ∃ x₁ α : ℂ, Tendsto (paraRay (9 / 56)) (𝓝[>] 1) (𝓝 x₁) ∧ Tendsto (paraRay (15 / 56)) (𝓝[>] 1) (𝓝 x₁) ∧ TipX1 x₁ α := by
  obtain ⟨r₀, hr, l₁, l₂⟩ := sevenths_land_together
  obtain ⟨x₁, m₁, m₂, -, -⟩ := exists_wake_C0 hr l₁ l₂
  obtain ⟨α, T⟩ := tipX1_of_ne hr l₁ l₂ m₁ m₂ fun e => x1_ne_root hr l₁ l₂ (e ▸ m₁)
  exact ⟨x₁, α, m₁, m₂, T⟩

/-- **Lemma T holds at the branch point `x₁`**, the landing point of the parameter rays `9/56`, `11/56`, `15/56`: every return budget has a
realization in the parameter plane at `x₁`. -/
theorem nonempty_parameterRealization_x1 : ∃ x₁ ∈ frontier MandelbrotSet, Tendsto (paraRay (9 / 56)) (𝓝[>] 1) (𝓝 x₁) ∧
    Tendsto (paraRay (11 / 56)) (𝓝[>] 1) (𝓝 x₁) ∧ Tendsto (paraRay (15 / 56)) (𝓝[>] 1) (𝓝 x₁) ∧
    ∀ B : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet x₁ B) := by
  obtain ⟨x₁, α, m₁, m₂, T⟩ := exists_x1
  obtain ⟨x, H⟩ := exists_sixthNest
  have e₁ := H.land₁ 1
  have e₂ := H.land₂ 1
  rw [show sixthL 1 = 9 / 56 by unfold sixthL; norm_num] at e₁
  rw [show sixthR 1 = 11 / 56 by unfold sixthR; norm_num, tendsto_nhds_unique e₁ m₁] at e₂
  exact ⟨x₁, mem_frontier_of_tendsto m₁, m₁, e₂, m₂, fun B => T.goodParam.nonempty_parameterRealization B⟩

end

end MLC.Quadratic
