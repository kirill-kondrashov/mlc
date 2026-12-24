import Mlc.Research.PairTransfer

/-!
# The side of an image of the critical value is locally constant

`FDynAngleMatch.lean` treats the side of the critical value `c` with respect to a pair of rays of `f_c`. Here the point is `f_c^j(c)`.

* `angleIn_of_joinedOff_ray`: a point `R_η(ρ)` above the critical level that is joined to the sector `(θ₁, θ₂)` off the continued rays has its angle `η` in
  this sector.
* **`iterate_side_eventually`**: let the rays `a`, `b` of `f_d`, `d ∈ M`, land together (`SideData`), and let `f_d^j(d)` be joined to a sector point off
  the two rays. For `c ∈ M` near `d` the point `f_c^j(c)` is joined to the same sector point; for `c = R_ξ(r) ∉ M` near `d` the angle `2^j ξ` is in the
  sector.
* `per_of_lands_periodic`: a preperiodic ray that lands at a periodic point is periodic, if `0` is not on the orbit of the point.

By hand: classical. No improvement on the literature.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c d : ℂ} {a b : ℝ}

/-- **The angle of a ray point that is joined to a sector off the continued rays.** -/
theorem angleIn_of_joinedOff_ray (c : ℂ) {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) {E₁ E₂ : ℝ → ℂ} {w : ℂ} (hE₁c : ContinuousOn E₁ (Ioi 1))
    (hE₂c : ContinuousOn E₂ (Ioi 1)) (hE₁l : Tendsto E₁ (𝓝[>] 1) (𝓝 w)) (hE₂l : Tendsto E₂ (𝓝[>] 1) (𝓝 w))
    (hE₁r : ∀ s : ℝ, Real.exp (green_function c 0) < s → E₁ s = dynRay c θ₁ s)
    (hE₂r : ∀ s : ℝ, Real.exp (green_function c 0) < s → E₂ s = dynRay c θ₂ s)
    (hE₁g : ∀ s : ℝ, 1 < s → green_function c (E₁ s) = Real.log s) (hE₂g : ∀ s : ℝ, 1 < s → green_function c (E₂ s) = Real.log s)
    {η ρ : ℝ} (hρ : Real.exp (green_function c 0) < ρ) {φ s₀ : ℝ} (hs₀ : green_function c 0 < s₀) (hφ : θ₁ < φ ∧ φ < θ₂)
    (hJ : JoinedOff (contGraph E₁ E₂ w) (dynRay c η ρ) (extRay (psiU c) φ s₀)) : AngleIn θ₁ θ₂ η := by
  have hρ1 : 1 < ρ := (one_le_exp_green_zero c).trans_lt hρ
  have hlog : green_function c 0 < Real.log ρ := (Real.lt_log_iff_exp_lt (by linarith)).2 hρ
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, θ₁ < η + k ∧ η + k ≤ θ₁ + 1 := by
    refine ⟨⌊θ₁ - η⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (θ₁ - η), Int.floor_le (θ₁ - η)]
  have hpt : dynRay c η ρ = extRay (psiU c) (η + k) (Real.log ρ) := by
    rw [extRay_eq_dynRay, Real.exp_log (by linarith), dynRay_angle]
  have hoff : dynRay c η ρ ∉ contGraph E₁ E₂ w := by
    obtain ⟨q, h0, -, hq⟩ := id hJ
    exact h0 ▸ hq 0
  refine ⟨k, hk1, ?_⟩
  by_contra hcon
  rcases (not_lt.1 hcon).eq_or_lt with e | h
  · exact hoff (Or.inr ⟨ρ, hρ1, by rw [hE₂r ρ hρ, e, dynRay_angle]⟩)
  rcases hk2.eq_or_lt with e | h'
  · refine hoff (Or.inl (Or.inr ⟨ρ, hρ1, ?_⟩))
    have h1 : θ₁ = η + ((k - 1 : ℤ) : ℝ) := by push_cast; linarith
    rw [hE₁r ρ hρ, h1, dynRay_angle]
  · rw [hpt] at hJ
    exact continued_curves_noPath c h12 h21 hE₁c hE₂c hE₁l hE₂l hE₁r hE₂r hE₁g hE₂g hφ ⟨h, h'⟩ hs₀ hlog hJ.symm

/-- **The side of `f_c^j(c)` is locally constant, inside and outside `M`.** -/
theorem iterate_side_eventually (hd : d ∈ MandelbrotSet) (h12 : a < b) (h21 : b < a + 1) (hD : SideData a b d) {w : ℂ} (hw : Lands d a w) (j : ℕ)
    {φ s₀ : ℝ} (hs₀ : 0 < s₀) (hJ : JoinedOff (rayGraph (psiU d) a b w) ((fc d)^[j] d) (extRay (psiU d) φ s₀)) :
    ∀ᶠ c in 𝓝 d, (c ∈ MandelbrotSet → ∃ v, Lands c a v ∧ Lands c b v ∧
        JoinedOff (rayGraph (psiU c) a b v) ((fc c)^[j] c) (extRay (psiU c) φ s₀)) ∧
      (c ∉ MandelbrotSet → a < φ → φ < b → ∀ ξ r : ℝ, 1 < r → paraRay ξ r = c → AngleIn a b (2 ^ j * ξ)) := by
  obtain ⟨z₀, w₀, k, p, m₁, m₂, hp, hm1, hm2, hz1, hz2, hrep, hw1, hw2, hdr, -⟩ := hD
  obtain rfl := tendsto_nhds_unique hw1 hw
  obtain ⟨δ, hδ, H⟩ := side_stable hd hp hm1 hm2 hz1 hz2 hrep hw1 hw2 hdr hs₀ hJ
  have hcont : ContinuousAt (fun c : ℂ => (fc c)^[j] c) d :=
    (continuous_iterate_joint j).continuousAt.comp (f := fun c : ℂ => (c, c)) (continuousAt_id.prodMk continuousAt_id)
  filter_upwards [ball_mem_nhds d hδ, hcont (ball_mem_nhds _ hδ)] with c hc hc'
  rw [mem_ball, dist_eq_norm] at hc
  rw [mem_preimage, mem_ball, dist_eq_norm] at hc'
  obtain ⟨hlev, E1, E2, v, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H c hc
  have hJc : JoinedOff (contGraph E1 E2 v) ((fc c)^[j] c) (extRay (psiU c) φ s₀) := h9 _ hc'
  refine ⟨fun hcM => ?_, fun _ ha hb ξ r hr hcξ => ?_⟩
  · have hexp : Real.exp (green_function c 0) = 1 := exp_green_zero_of_mem hcM
    refine ⟨v, h3.congr' ?_, h4.congr' ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with s hs using h5 s (by rw [hexp]; exact hs)
    · filter_upwards [self_mem_nhdsWithin] with s hs using h6 s (by rw [hexp]; exact hs)
    · rwa [contGraph_eq_rayGraph hcM h5 h6] at hJc
  · have hr' : Real.exp (green_function c 0) < r := by rw [← hcξ]; exact exp_green_zero_paraRay_lt hr
    have e : (fc c)^[j] c = dynRay c (2 ^ j * ξ) (r ^ (2 ^ j)) := by
      have h := iterate_dynRay c j ξ r hr'
      have h' := dynRay_paraRay (θ := ξ) hr
      rw [hcξ] at h'
      rwa [h'] at h
    rw [e] at hJc
    exact angleIn_of_joinedOff_ray c h12 h21 h1 h2 h3 h4 h5 h6 h7 h8 (hr'.trans_le (le_self_pow₀ hr.le (by positivity))) (Real.exp_lt_exp.1 hlev)
      ⟨ha, hb⟩ hJc

/-! ## Rays at a periodic point -/

/-- Two rays at one point with the same image are equal, if the point does not fall on `0`. -/
lemma eq_add_int_of_pow (hc : c ∈ MandelbrotSet) {x y : ℝ} {z : ℂ} (hx : Lands c x z) (hy : Lands c y z) (h0 : ∀ i, (fc c)^[i] z ≠ 0) (N : ℕ) :
    (∃ l : ℤ, (2 : ℝ) ^ N * x = 2 ^ N * y + l) → ∃ l : ℤ, x = y + l := by
  induction N generalizing x y z with
  | zero => rintro ⟨l, hl⟩; exact ⟨l, by simpa using hl⟩
  | succ N ih =>
    rintro ⟨l, hl⟩
    obtain ⟨t, ht⟩ := ih (x := 2 * x) (y := 2 * y) (z := fc c z) (by simpa using hx.iterate hc 1) (by simpa using hy.iterate hc 1)
      (fun i => by rw [← Function.iterate_succ_apply]; exact h0 _) ⟨l, by rw [pow_succ] at hl; linear_combination hl⟩
    rcases Int.even_or_odd' t with ⟨s, rfl | rfl⟩
    · exact ⟨s, by push_cast at ht; linarith⟩
    · refine absurd (landing_eq_zero_of_half hc hy (tendsto_dynRay_add_int (-s) ?_ hx)) (h0 0)
      push_cast at ht ⊢; linarith

/-- **A preperiodic ray that lands at a periodic point is periodic.** -/
theorem per_of_lands_periodic (hc : c ∈ MandelbrotSet) {t : ℝ} {z : ℂ} {K q N : ℕ} (hq : 1 ≤ q) {m : ℤ}
    (hm : (2 : ℝ) ^ q * (2 ^ K * t) = 2 ^ K * t + m) (hl : Lands c t z) (hN : 1 ≤ N) (hz : (fc c)^[N] z = z) (h0 : ∀ i, (fc c)^[i] z ≠ 0) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∃ l : ℤ, (2 : ℝ) ^ Q * t = t + l := by
  set S := q * (N * (K + 1)) with hS
  have hNK : 1 ≤ N * (K + 1) := Nat.mul_pos hN (by omega)
  have hKS : K ≤ S := by
    have h1 : K + 1 ≤ N * (K + 1) := Nat.le_mul_of_pos_left _ hN
    have h2 : N * (K + 1) ≤ S := Nat.le_mul_of_pos_left _ hq
    omega
  have hzS : (fc c)^[S] z = z := by
    rw [show S = N * (q * (K + 1)) by rw [hS]; ring, Function.iterate_mul]; exact Function.iterate_fixed hz _
  have hl' : Lands c (2 ^ S * t) z := by have := hl.iterate hc S; rwa [hzS] at this
  obtain ⟨j, hj⟩ := exists_period_mul (Q := q) ⟨m, hm⟩ (N * (K + 1))
  have e : (2 : ℝ) ^ S = 2 ^ (S - K) * 2 ^ K := by rw [← pow_add]; congr 1; omega
  obtain ⟨l, hl⟩ := eq_add_int_of_pow hc hl' hl h0 S ⟨2 ^ (S - K) * j, by
    push_cast
    have h1 : (2 : ℝ) ^ S * (2 ^ (S - K) * (2 ^ K * t)) = 2 ^ (S - K) * (2 ^ K * t) + 2 ^ (S - K) * j := by linear_combination (2 : ℝ) ^ (S - K) * hj
    calc (2 : ℝ) ^ S * (2 ^ S * t) = 2 ^ S * (2 ^ (S - K) * (2 ^ K * t)) := by rw [← mul_assoc (2 ^ (S - K)), ← e]
      _ = 2 ^ S * t + 2 ^ (S - K) * j := by rw [h1, ← mul_assoc, ← e]⟩
  exact ⟨S, Nat.mul_pos hq hNK, l, hl⟩

end

end MLC.Quadratic
