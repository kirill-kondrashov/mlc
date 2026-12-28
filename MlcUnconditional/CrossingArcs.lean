import MlcUnconditional.ThreeBridges

/-!
# Arcs in a half plane with linked ends meet

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal; no Jordan curve theorem.

* **`not_linked`**: two disjoint connected sets in the closed upper half plane, one of them closed, cannot contain real points `x, x'` and `y, y'` with `x < y < x' < y'`.

If they were disjoint, `(z - y) / (z - y')` would have a continuous logarithm on the first set together with the lower half circle from `x` to `x'`. On both parts it is an explicit branch up to a constant, and the two branches differ by `0` at `x` and by `2 π i` at `x'`.
-/

open Set Filter Topology Metric Complex
open scoped ComplexConjugate
open TauCeti

namespace MLC.Plane

noncomputable section

/-- The logarithm is continuous on the closed upper half plane without `0`. -/
lemma continuousOn_log_upper : ContinuousOn log {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  rintro z ⟨h1, h2⟩
  by_cases h : z ∈ slitPlane
  · exact (continuousAt_clog h).continuousWithinAt
  · have h3 : z.im = 0 := by
      by_contra h4; exact h (.inr h4)
    have h4 : z.re < 0 := by
      refine lt_of_le_of_ne (not_lt.1 fun h5 => h (.inl h5)) fun h5 => h2 (Complex.ext h5 h3)
    exact (continuousWithinAt_log_of_re_neg_of_im_zero h4 h3).mono fun w hw => hw.1

/-- A logarithm of `(z - y) / (z - y')` on the closed upper half plane. -/
def upperLog (y y' : ℝ) (z : ℂ) : ℂ := log (z - y) - log (z - y')

lemma upperLog_exp {y y' : ℝ} {z : ℂ} (h : z ≠ y) (h' : z ≠ y') : exp (upperLog y y' z) = (z - y) / (z - y') := by
  rw [upperLog, exp_sub, exp_log (sub_ne_zero.2 h), exp_log (sub_ne_zero.2 h')]

lemma continuousOn_upperLog (y y' : ℝ) : ContinuousOn (upperLog y y') {z : ℂ | 0 ≤ z.im ∧ z ≠ y ∧ z ≠ y'} := by
  have key : ∀ t : ℝ, (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ y ∧ z ≠ y'}, z ≠ t) → ContinuousOn (fun z : ℂ => log (z - t)) {z : ℂ | 0 ≤ z.im ∧ z ≠ y ∧ z ≠ y'} := fun t ht =>
    continuousOn_log_upper.comp (by fun_prop) fun z hz => ⟨by simpa using hz.1, sub_ne_zero.2 (ht z hz)⟩
  exact (key y fun z hz => hz.2.1).sub (key y' fun z hz => hz.2.2)

/-- Its values on the line. -/
lemma upperLog_im {y y' x : ℝ} (h : x ≠ y) (h' : x ≠ y') : (upperLog y y' x).im = (if x < y then Real.pi else 0) - if x < y' then Real.pi else 0 := by
  have key : ∀ t : ℝ, x ≠ t → (log ((x : ℂ) - t)).im = if x < t then Real.pi else 0 := fun t ht => by
    rw [← ofReal_sub, log_im]
    split_ifs with hlt
    · exact arg_ofReal_of_neg (by linarith)
    · exact arg_ofReal_of_nonneg (by linarith)
  rw [upperLog, sub_im, key y h, key y' h']

/-- **Arcs with linked ends meet.** -/
theorem not_linked {E₁ E₂ : Set ℂ} (hE₁ : IsClosed E₁) (h1 : IsPreconnected E₁) (h2 : IsPreconnected E₂) (u1 : ∀ z ∈ E₁, 0 ≤ z.im) (u2 : ∀ z ∈ E₂, 0 ≤ z.im) (hd : Disjoint E₁ E₂) {x x' y y' : ℝ} (hx : (x : ℂ) ∈ E₁) (hx' : (x' : ℂ) ∈ E₁) (hy : (y : ℂ) ∈ E₂) (hy' : (y' : ℂ) ∈ E₂)
    (i1 : x < y) (i2 : y < x') (i3 : x' < y') : False := by
  -- the lower half circle
  set c : ℝ := (x + x') / 2 with hc
  set r : ℝ := (x' - x) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set f : ℝ → ℂ := fun θ => c + r * exp (θ * I) with hf
  have hfc : Continuous f := by fun_prop
  set C : Set ℂ := f '' Icc (-Real.pi) 0 with hC
  have hCc : IsCompact C := isCompact_Icc.image hfc
  have hCp : IsPreconnected C := isPreconnected_Icc.image f hfc.continuousOn
  have hfim : ∀ θ, (f θ).im = r * Real.sin θ := fun θ => by
    simp only [hf, add_im, ofReal_im, zero_add, im_ofReal_mul, exp_ofReal_mul_I_im]
  have hfre : ∀ θ, (f θ).re = c + r * Real.cos θ := fun θ => by
    simp only [hf, add_re, ofReal_re, re_ofReal_mul, exp_ofReal_mul_I_re]
  have hpi := Real.pi_pos
  have ex : f (-Real.pi) = x := by
    refine Complex.ext ?_ ?_
    · rw [hfre, Real.cos_neg, Real.cos_pi, ofReal_re, hc, hr]; ring
    · rw [hfim, Real.sin_neg, Real.sin_pi, ofReal_im]; ring
  have ex' : f 0 = x' := by
    refine Complex.ext ?_ ?_
    · rw [hfre, Real.cos_zero, ofReal_re, hc, hr]; ring
    · rw [hfim, Real.sin_zero, ofReal_im]; ring
  have hxC : (x : ℂ) ∈ C := ⟨-Real.pi, ⟨le_rfl, by linarith⟩, ex⟩
  have hx'C : (x' : ℂ) ∈ C := ⟨0, ⟨by linarith, le_rfl⟩, ex'⟩
  -- it meets the closed upper half plane only at the ends
  have hClow : ∀ z ∈ C, z.im ≤ 0 ∧ (0 ≤ z.im → z = x ∨ z = x') := by
    rintro _ ⟨θ, hθ, rfl⟩
    have h3 : Real.sin θ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ.2 hθ.1
    refine ⟨by rw [hfim]; exact mul_nonpos_of_nonneg_of_nonpos hr0.le h3, fun h4 => ?_⟩
    rcases eq_or_lt_of_le hθ.1 with h5 | h5
    · exact .inl (h5 ▸ ex)
    rcases eq_or_lt_of_le hθ.2 with h6 | h6
    · exact .inr (h6 ▸ ex')
    · rw [hfim] at h4
      have := mul_neg_of_pos_of_neg hr0 (Real.sin_neg_of_neg_of_neg_pi_lt h6 h5)
      linarith
  have hne : ∀ {s t : ℝ}, s ≠ t → (s : ℂ) ≠ t := fun h => by exact_mod_cast h
  have hyE : (y : ℂ) ∉ E₁ := fun h => disjoint_left.1 hd h hy
  have hy'E : (y' : ℂ) ∉ E₁ := fun h => disjoint_left.1 hd h hy'
  have hoffC : ∀ z ∈ E₂, z ∉ C := fun z hz hzC => by
    rcases (hClow z hzC).2 (u2 z hz) with h | h
    · exact disjoint_left.1 hd (h ▸ hx) hz
    · exact disjoint_left.1 hd (h ▸ hx') hz
  -- the logarithm on the closed curve
  have hA : IsClosed (E₁ ∪ C) := hE₁.union hCc.isClosed
  have hE₂A : E₂ ⊆ (E₁ ∪ C)ᶜ := fun z hz h => h.elim (fun h => disjoint_left.1 hd h hz) (hoffC z hz)
  obtain ⟨ℓ, l1, l2⟩ := hasContinuousLogOn_sub_div_sub hA (h2.subset_connectedComponentIn hy hE₂A hy')
  have hoffy : ∀ z ∈ E₁ ∪ C, z ≠ y ∧ z ≠ y' := fun z hz => ⟨fun h => hE₂A hy (h ▸ hz), fun h => hE₂A hy' (h ▸ hz)⟩
  -- the first part
  have e1 : ℓ x' - upperLog y y' x' = ℓ x - upperLog y y' x := by
    have g1 : EqOn (fun z => ℓ z - (ℓ x - upperLog y y' x)) (upperLog y y') E₁ := by
      refine eqOn_of_exp_eq h1 hx ((l1.mono subset_union_left).sub continuousOn_const) ((continuousOn_upperLog y y').mono fun z hz => ⟨u1 z hz, hoffy z (.inl hz)⟩) (fun z hz => ?_) (by ring)
      have n1 := hoffy z (.inl hz)
      have n2 := hoffy x (.inl hx)
      have h3 : exp (ℓ z) = (z - y) / (z - y') := l2 (.inl hz)
      have h4 : exp (ℓ x) = ((x : ℂ) - y) / (x - y') := l2 (.inl hx)
      rw [exp_sub, exp_sub, h3, h4, upperLog_exp n1.1 n1.2, upperLog_exp n2.1 n2.2, div_self (div_ne_zero (sub_ne_zero.2 n2.1) (sub_ne_zero.2 n2.2)), div_one]
    have := g1 hx'
    simp only at this
    linear_combination this
  -- the lower half circle, with the conjugate branch
  have e2 : ℓ x' - conj (upperLog y y' x') = ℓ x - conj (upperLog y y' x) := by
    set lo : ℂ → ℂ := fun z => conj (upperLog y y' (conj z)) with hlo
    have hlox : ∀ t : ℝ, lo t = conj (upperLog y y' t) := fun t => by simp only [hlo, conj_ofReal]
    have hexp : ∀ z : ℂ, z ≠ y → z ≠ y' → exp (lo z) = (z - y) / (z - y') := fun z hz hz' => by
      have a1 : conj z ≠ y := fun h => hz (by rw [← conj_conj z, h, conj_ofReal])
      have a2 : conj z ≠ y' := fun h => hz' (by rw [← conj_conj z, h, conj_ofReal])
      simp only [hlo]
      rw [exp_conj, upperLog_exp a1 a2]; simp
    have g1 : EqOn (fun z => ℓ z - (ℓ x - lo x)) lo C := by
      refine eqOn_of_exp_eq hCp hxC ((l1.mono subset_union_right).sub continuousOn_const) ?_ (fun z hz => ?_) (by ring)
      · refine continuous_conj.comp_continuousOn ((continuousOn_upperLog y y').comp continuous_conj.continuousOn fun z hz => ?_)
        have n1 := hoffy z (.inr hz)
        refine ⟨by rw [conj_im]; linarith [(hClow z hz).1], fun h => n1.1 (by rw [← conj_conj z, h, conj_ofReal]), fun h => n1.2 (by rw [← conj_conj z, h, conj_ofReal])⟩
      · have n1 := hoffy z (.inr hz)
        have n2 := hoffy x (.inr hxC)
        have h3 : exp (ℓ z) = (z - y) / (z - y') := l2 (.inr hz)
        have h4 : exp (ℓ x) = ((x : ℂ) - y) / (x - y') := l2 (.inr hxC)
        rw [exp_sub, exp_sub, h3, h4, hexp z n1.1 n1.2, hexp x n2.1 n2.2, div_self (div_ne_zero (sub_ne_zero.2 n2.1) (sub_ne_zero.2 n2.2)), div_one]
    have := g1 hx'C
    simp only at this
    rw [hlox, hlox] at this
    linear_combination this
  -- compare the imaginary parts
  have e3 := congrArg im (sub_eq_sub_iff_sub_eq_sub.1 (show ℓ x' - upperLog y y' x' - (ℓ x' - conj (upperLog y y' x')) = ℓ x - upperLog y y' x - (ℓ x - conj (upperLog y y' x)) by rw [e1, e2]))
  have m1 := upperLog_im (y := y) (y' := y') (x := x) i1.ne (by linarith : x < y').ne
  have m2 := upperLog_im (y := y) (y' := y') (x := x') i2.ne' i3.ne
  rw [ite_eq_left i1, ite_eq_left (by linarith : x < y')] at m1
  rw [ite_eq_right (not_lt.2 i2.le), ite_eq_left i3] at m2
  simp only [sub_im, conj_im] at e3
  rw [m1, m2] at e3
  linarith

end

end MLC.Plane
