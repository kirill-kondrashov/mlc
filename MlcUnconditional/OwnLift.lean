import MlcUnconditional.PrimitiveFrame
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# No class of arcs is its own lift

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, primitive levels. No code of Kurik, no result of Jaswal.

* `arg_le_of_collars`: a holomorphic self-map of the half plane that maps small sectors at `(0, ∞)` into small sectors does not increase the argument.
* `gauge a b w`: the cotangent of the angle at which the interval `(a, b)` is seen from `w`, up to a factor. For two disjoint intervals there is a curve of points at which a convex combination of the two gauges has its strict minimum.
* **`eq_id_of_gauges`**: a holomorphic self-map of the half plane that increases neither of the two gauges is the identity.
* **`no_own_lift`**: let `f : Y' → Y` be a covering, `Y' ⊂ Y` a proper subdomain, `β` a path in `Y'` between two holes that are islands. Then `β` and `f ∘ β` are not of one class in `Y`.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles

noncomputable section

/-- **The argument does not increase.** -/
theorem arg_le_of_collars {j : ℂ → ℂ} (hj : DifferentiableOn ℂ j upper) (hm : MapsTo j upper upper) (hc : ∀ θ > 0, ∃ θ' > 0, ∀ z ∈ upper, arg z < θ' → arg (j z) < θ) {z : ℂ} (hz : z ∈ upper) : arg (j z) ≤ arg z := by
  have hzim : 0 < z.im := hz
  have hz0 : z ≠ 0 := fun h => by rw [h] at hzim; simp at hzim
  have harg : ∀ {w : ℂ}, w ∈ upper → 0 < arg w ∧ arg w < Real.pi := fun {w} hw => by
    have hw' : 0 < w.im := hw
    exact ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hw'.le) fun h => hw'.ne' (arg_eq_zero_iff.1 h.symm).2, arg_lt_pi_iff.2 (.inr hw'.ne')⟩
  obtain ⟨a1, a2⟩ := harg hz
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨θ', hθ', h1⟩ := hc ε hε
  -- the strip
  set a := min (θ' / 2) (arg z) with ha
  set η := min ε (Real.pi - arg z) with hη
  have ha0 : 0 < a := lt_min (by linarith) a1
  have hη0 : 0 < η := lt_min hε (by linarith)
  set b := Real.pi - η with hb
  have hb1 : b < Real.pi := by linarith
  have haz : a ≤ arg z := min_le_right _ _
  have hbz : arg z ≤ b := by have := min_le_right ε (Real.pi - arg z); linarith
  have hexp : ∀ ζ : ℂ, 0 < ζ.im → ζ.im < Real.pi → exp ζ ∈ upper ∧ arg (exp ζ) = ζ.im := fun ζ h2 h3 => by
    refine ⟨?_, ?_⟩
    · show 0 < (exp ζ).im
      rw [exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h2 h3)
    · rw [← log_im, log_exp (by linarith) h3.le]
  set f : ℂ → ℂ := fun ζ => exp (-I * (log (j (exp ζ)) - ζ)) with hf
  have hnorm : ∀ ζ : ℂ, ‖f ζ‖ = Real.exp (arg (j (exp ζ)) - ζ.im) := fun ζ => by
    simp only [hf, norm_exp]
    congr 1
    simp [log_im]
  have hd : DifferentiableOn ℂ f (im ⁻¹' Ioo 0 Real.pi) := by
    have h2 : DifferentiableOn ℂ (fun ζ : ℂ => j (exp ζ)) (im ⁻¹' Ioo 0 Real.pi) := hj.comp differentiable_exp.differentiableOn fun ζ hζ => (hexp ζ hζ.1 hζ.2).1
    have h3 : DifferentiableOn ℂ (fun ζ : ℂ => log (j (exp ζ))) (im ⁻¹' Ioo 0 Real.pi) := h2.clog fun ζ hζ => .inr (show 0 < (j (exp ζ)).im from hm (hexp ζ hζ.1 hζ.2).1).ne'
    exact ((h3.sub differentiableOn_id).const_mul _).cexp
  have hcl : closure (im ⁻¹' Ioo a b) ⊆ im ⁻¹' Ioo 0 Real.pi := by
    refine (closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_im)).trans ?_
    exact fun ζ hζ => ⟨ha0.trans_le hζ.1, hζ.2.trans_lt hb1⟩
  have hfin := PhragmenLindelof.horizontal_strip (f := f) (a := a) (b := b) (C := Real.exp ε) (z := log z) (hd.mono hcl).diffContOnCl ?_ ?_ ?_ (by rw [log_im]; exact haz) (by rw [log_im]; exact hbz)
  · rw [hnorm, Real.exp_le_exp, exp_log hz0, log_im] at hfin; linarith
  · refine ⟨-1, ?_, 0, ?_⟩
    · rcases le_or_gt a b with h | h
      · exact lt_of_lt_of_le (by norm_num) (div_nonneg Real.pi_pos.le (sub_nonneg.2 h))
      · linarith
    · refine Asymptotics.IsBigO.of_bound (Real.exp Real.pi) ?_
      refine Filter.mem_inf_of_right (mem_principal.2 fun ζ hζ => ?_)
      have h2 : 0 < ζ.im := ha0.trans hζ.1
      show ‖f ζ‖ ≤ _
      rw [hnorm, zero_mul, Real.exp_zero, norm_one, mul_one, Real.exp_le_exp]
      have := (harg (hm (hexp ζ h2 (hζ.2.trans hb1)).1)).2
      linarith
  · intro ζ hζ
    have h2 : ζ.im < Real.pi := by rw [hζ]; linarith
    have h3 := hexp ζ (hζ ▸ ha0) h2
    have h4 := h1 _ h3.1 (by rw [h3.2, hζ]; have := min_le_left (θ' / 2) (arg z); linarith)
    rw [hnorm, Real.exp_le_exp]; linarith [hζ ▸ ha0]
  · intro ζ hζ
    have h2 : 0 < ζ.im := by rw [hζ]; linarith
    have h3 := harg (hm (hexp ζ h2 (hζ ▸ hb1)).1)
    have h4 := min_le_left ε (Real.pi - arg z)
    rw [hnorm, Real.exp_le_exp]; linarith [h3.2]

/-! ### Two intervals -/

/-- The cotangent of the angle at which `(a, b)` is seen from `w`, times `b - a`. -/
def gauge (a b : ℝ) (w : ℂ) : ℝ := ((w.re - a) * (w.re - b) + w.im ^ 2) / w.im

/-- For `w` in the half plane a smaller argument is a larger cotangent. -/
lemma cot_le_of_arg_le {u v : ℂ} (hu : u ∈ upper) (hv : v ∈ upper) (h : arg u ≤ arg v) : v.re / v.im ≤ u.re / u.im := by
  have hu' : 0 < u.im := hu
  have hv' : 0 < v.im := hv
  rw [div_le_div_iff₀ hv' hu']
  have h1 : 0 ≤ Real.sin (arg v - arg u) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [arg_le_pi v, arg_nonneg_iff.2 hu'.le])
  rw [Real.sin_sub] at h1
  have e1 := norm_mul_cos_arg u
  have e2 := norm_mul_sin_arg u
  have e3 := norm_mul_cos_arg v
  have e4 := norm_mul_sin_arg v
  rw [← e1, ← e2, ← e3, ← e4]
  nlinarith [mul_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v)) h1]

/-- The gauge of a mark in its coordinate. -/
lemma gauge_eq {m : Moebius} (hrs : 0 < m.r * m.s) {w : ℂ} (hw : w ∈ upper) : (m.inv.onPlane w).re / (m.inv.onPlane w).im = -(m.r * m.s) * gauge (m.onLine 0) (m.p / m.r) w := by
  have hw' : 0 < w.im := hw
  have hr : m.r ≠ 0 := left_ne_zero_of_mul hrs.ne'
  have hs : m.s ≠ 0 := right_ne_zero_of_mul hrs.ne'
  have hdet := m.det
  set D : ℂ := (-m.r : ℝ) * w + (m.p : ℝ) with hD
  set A : ℂ := (m.s : ℝ) * w + (-m.q : ℝ) with hA
  have hDre : D.re = -m.r * w.re + m.p := by simp [hD]
  have hDim : D.im = -m.r * w.im := by simp [hD]
  have hAre : A.re = m.s * w.re - m.q := by simp [hA]; ring
  have hAim : A.im = m.s * w.im := by simp [hA]
  have hD0 : 0 < normSq D := by
    refine normSq_pos.2 fun h => ?_
    have : D.im = 0 := by rw [h]; simp
    rw [hDim] at this
    exact (mul_ne_zero (neg_ne_zero.2 hr) hw'.ne') this
  have hz : m.inv.onPlane w = A / D := by
    simp [Moebius.onPlane, Moebius.inv, hA, hD]
  have h1 : (A / D).re = (A.re * D.re + A.im * D.im) / normSq D := by rw [div_re]; ring
  have h2 : (A / D).im = (A.im * D.re - A.re * D.im) / normSq D := by rw [div_im]; ring
  rw [hz, h1, h2, div_div_div_cancel_right₀ hD0.ne', hDre, hDim, hAre, hAim]
  have h3 : m.s * w.im * (-m.r * w.re + m.p) - (m.s * w.re - m.q) * (-m.r * w.im) = w.im := by linear_combination w.im * hdet
  have h4 : m.onLine 0 = m.q / m.s := by simp [Moebius.onLine, Moebius.den]
  rw [h3, gauge, h4]
  field_simp
  ring

/-- **If the argument in the coordinate of a mark does not increase, neither does the gauge.** -/
lemma gauge_le {m : Moebius} (hrs : 0 < m.r * m.s) {w z : ℂ} (hw : w ∈ upper) (hz : z ∈ upper) (h : arg (m.inv.onPlane w) ≤ arg (m.inv.onPlane z)) : gauge (m.onLine 0) (m.p / m.r) w ≤ gauge (m.onLine 0) (m.p / m.r) z := by
  have h1 := cot_le_of_arg_le (Moebius.onPlane_im hw) (Moebius.onPlane_im hz) h
  rw [gauge_eq hrs hw, gauge_eq hrs hz] at h1
  nlinarith

/-- The point of the strict minimum. -/
lemma eq_of_gauges {a₁ b₁ a₂ b₂ l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) {s D : ℝ} (hs : s = l * (a₁ + b₁) + (1 - l) * (a₂ + b₂)) (hD : D = 4 * (l * (a₁ * b₁) + (1 - l) * (a₂ * b₂)) - s ^ 2) (hD0 : 0 < D) {w : ℂ} (hw : w ∈ upper)
    (g1 : gauge a₁ b₁ w ≤ gauge a₁ b₁ ⟨s / 2, √D / 2⟩) (g2 : gauge a₂ b₂ w ≤ gauge a₂ b₂ ⟨s / 2, √D / 2⟩) : w = ⟨s / 2, √D / 2⟩ := by
  have hw' : 0 < w.im := hw
  have hR : 0 < √D := Real.sqrt_pos.2 hD0
  have hR2 : √D ^ 2 = D := Real.sq_sqrt hD0.le
  have key : ∀ x y : ℝ, 0 < y → l * gauge a₁ b₁ ⟨x, y⟩ + (1 - l) * gauge a₂ b₂ ⟨x, y⟩ = ((x - s / 2) ^ 2 + (y - √D / 2) ^ 2) / y + √D := fun x y hy => by
    simp only [gauge]
    rw [eq_div_of_mul_eq hy.ne' (show (((x - s / 2) ^ 2 + (y - √D / 2) ^ 2) / y + √D) * y = (x - s / 2) ^ 2 + (y - √D / 2) ^ 2 + √D * y by field_simp), mul_div_assoc', mul_div_assoc', ← add_div]
    congr 1
    have e : (y - √D / 2) ^ 2 = y ^ 2 - √D * y + D / 4 := by linear_combination hR2 / 4
    rw [e, hD, hs]; ring
  have h3 := key w.re w.im hw'
  have h4 := key (s / 2) (√D / 2) (by positivity)
  have h5 : l * gauge a₁ b₁ w + (1 - l) * gauge a₂ b₂ w ≤ √D := by
    have := add_le_add (mul_le_mul_of_nonneg_left g1 h0) (mul_le_mul_of_nonneg_left g2 (sub_nonneg.2 h1))
    rw [h4] at this; simpa using this
  have h6 : l * gauge a₁ b₁ w + (1 - l) * gauge a₂ b₂ w = ((w.re - s / 2) ^ 2 + (w.im - √D / 2) ^ 2) / w.im + √D := h3
  have h7 : ((w.re - s / 2) ^ 2 + (w.im - √D / 2) ^ 2) / w.im ≤ 0 := by linarith
  have h8 : (w.re - s / 2) ^ 2 + (w.im - √D / 2) ^ 2 ≤ 0 := by
    by_contra h; exact absurd h7 (not_le.2 (div_pos (not_le.1 h) hw'))
  have h9 : w.re - s / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (w.re - s / 2), sq_nonneg (w.im - √D / 2)])
  have h10 : w.im - √D / 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (w.re - s / 2), sq_nonneg (w.im - √D / 2)])
  exact Complex.ext (by show w.re = s / 2; linarith) (by show w.im = √D / 2; linarith)

/-- **A holomorphic self-map of the half plane that increases neither gauge of two disjoint intervals is the identity.** -/
theorem eq_id_of_gauges {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ < b₁) (h12 : b₁ < a₂) (h2 : a₂ < b₂) {j : ℂ → ℂ} (hj : DifferentiableOn ℂ j upper) (hm : MapsTo j upper upper) (g1 : ∀ z ∈ upper, gauge a₁ b₁ (j z) ≤ gauge a₁ b₁ z) (g2 : ∀ z ∈ upper, gauge a₂ b₂ (j z) ≤ gauge a₂ b₂ z) : ∀ z ∈ upper, j z = z := by
  set s : ℝ → ℝ := fun l => l * (a₁ + b₁) + (1 - l) * (a₂ + b₂) with hs
  set D : ℝ → ℝ := fun l => 4 * (l * (a₁ * b₁) + (1 - l) * (a₂ * b₂)) - s l ^ 2 with hD
  set ζ : ℝ → ℂ := fun l => ⟨s l / 2, √(D l) / 2⟩ with hζ
  set l₀ := (b₂ - a₂) / ((b₁ - a₁) + (b₂ - a₂)) with hl₀
  have hsum : 0 < (b₁ - a₁) + (b₂ - a₂) := by linarith
  have hl0 : 0 < l₀ := div_pos (by linarith) hsum
  have hl1 : l₀ < 1 := (div_lt_one hsum).2 (by linarith)
  have hDpos : 0 < D l₀ := by
    have e : D l₀ = 4 * (b₁ - a₁) * (b₂ - a₂) * ((b₂ - a₁) * (a₂ - b₁)) / ((b₁ - a₁) + (b₂ - a₂)) ^ 2 := by
      simp only [hD, hs, hl₀]; field_simp; ring
    rw [e]
    have := mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sub_pos.2 h1)) (sub_pos.2 h2)) (mul_pos (sub_pos.2 (h1.trans (h12.trans h2))) (sub_pos.2 h12))
    positivity
  have hsc : Continuous s := by fun_prop
  have hDc : Continuous D := by fun_prop
  have hζc : Continuous ζ := by
    have e : ζ = fun l => ((s l / 2 : ℝ) : ℂ) + ((√(D l) / 2 : ℝ) : ℂ) * I := funext fun l => by apply Complex.ext <;> simp [hζ]
    rw [e]; fun_prop
  have hζu : ∀ {l}, 0 < D l → ζ l ∈ upper := fun {l} h => by show 0 < √(D l) / 2; have := Real.sqrt_pos.2 h; positivity
  -- the points of the curve are fixed
  have hfix : ∀ᶠ l in 𝓝[≠] l₀, j (ζ l) = ζ l := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hDc.continuousAt.eventually (lt_mem_nhds hDpos), Ioo_mem_nhds hl0 hl1] with l h3 h4
    exact eq_of_gauges h4.1.le h4.2.le rfl rfl h3 (hm (hζu h3)) (g1 _ (hζu h3)) (g2 _ (hζu h3))
  have hne : Tendsto ζ (𝓝[≠] l₀) (𝓝[≠] ζ l₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hζc.tendsto l₀).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with l hl h
    have h3 : s l / 2 = s l₀ / 2 := congrArg re h
    have h4 : (l - l₀) * ((a₁ + b₁) - (a₂ + b₂)) = 0 := by simp only [hs] at h3; linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact hl (sub_eq_zero.1 h5)
    · linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] ζ l₀, j z = z := hne.frequently hfix.frequently
  have hO : IsOpen upper := isOpen_upper
  have hcon : IsPreconnected upper := (convex_halfSpace_im_gt 0).isPreconnected
  exact (hj.analyticOnNhd hO).eqOn_of_preconnected_of_frequently_eq (differentiableOn_id.analyticOnNhd hO) hcon (hζu hDpos) hfreq

/-- **The lift of the inclusion** of a subdomain. -/
theorem exists_inclusion_lift {Y Y' : Set ℂ} {P P' : ℂ → ℂ} (hP : Dom Y P) (hP' : Dom Y' P') (hsub : Y' ⊆ Y) : ∃ j₀ : ℂ → ℂ, DifferentiableOn ℂ j₀ upper ∧ MapsTo j₀ upper upper ∧ ∀ z ∈ upper, (P ∘ uncayley) (j₀ z) = (P' ∘ uncayley) z := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨w, hw, hwe⟩ := hP.cov.surjOn hP.isOpen hP.conn ⟨0, h0⟩ (hsub (hP'.cov.maps h0))
  obtain ⟨F, F1, F2, F3, -⟩ := hP.cov.lift P' hP'.cov.holo (fun z hz => hsub (hP'.cov.maps hz)) 0 h0 w hw hwe
  have hund : DifferentiableOn ℂ uncayley upper := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (2 * I * w + 1) / (2 * I * w - 1)) z := by fun_prop (disch := exact uncayley_den hz)
    exact h1.differentiableWithinAt
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  refine ⟨cayley 1 ∘ F ∘ uncayley, (differentiableOn_cayley norm_one).comp (F1.comp hund fun z hz => uncayley_mem hz) fun z hz => F2 (uncayley_mem hz), fun z hz => hC.mapsTo (F2 (uncayley_mem hz)), fun z hz => ?_⟩
  show P (uncayley (cayley 1 (F (uncayley z)))) = P' (uncayley z)
  rw [uncayley_cayley (F2 (uncayley_mem hz))]; exact F3 _ (uncayley_mem hz)

/-! ### The lift of a class -/

variable {k k' : ℕ} {Y Y' E' B : Set ℂ} {z' : ℂ} {K : Fin k → Set ℂ} {I : Fin k' → Set ℂ} {Pa : Fin k → ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ} {b : Fin k' → Fin k} {P₀ P₁ P' f : ℂ → ℂ} {l : Fin (k + 1) → ℝ}

/-- **No class is its own lift.** `f : Y' → Y` is a covering, `Y'` is a proper subdomain of `Y`, and the holes `K i`, `K j` of `Y` are islands. -/
theorem no_own_lift (S : HoleSystem Y (Fin.cons B K : Fin (k + 1) → Set ℂ) (Fin.cons P₁ Pa) l 0 P₀) (hR : ∀ i, RingCov Y (K i) (Pa i)) (H' : HoledDomain Y' E' I z' Pa') (hP' : Dom Y' P') (hsub : Y' ⊆ Y) (hYY : Y' ≠ Y)
    (hKc : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) (hf : Continuous f) (he : ∀ z ∈ ball (0 : ℂ) 1, f (P' z) = P₀ z) (hfib : ∀ i y, f y ∈ K i → ∃ c, b c = i ∧ y ∈ I c)
    {i j : Fin k} (hij : i ≠ j) {d d' : Fin k'} (hd : I d = K i) (hd' : I d' = K j) {β : ℝ → ℂ} (hβ : IsPath Y' (K i) (K j) β) (hfβ : IsPath Y (K i) (K j) (f ∘ β)) (h : SameLifts P₀ (Pa i) (Pa j) β (f ∘ β)) : False := by
  have hP : Dom Y P₀ := S.dom
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  have hle : ∀ z ∈ upper, f ((P' ∘ uncayley) z) = (P₀ ∘ uncayley) z := fun z hz => he _ (uncayley_mem hz)
  have hβ' : IsPath Y' (I d) (I d') β := by rw [hd, hd']; exact hβ
  -- a lift of `β` upstairs is a lift of its image
  obtain ⟨m', n', σ, l1, -, -, -, -⟩ := exists_hasMarks hP' (H'.ringCov d) (H'.ringCov d') hβ'
  have l2 : IsLift P₀ (f ∘ β) σ := ⟨l1.cont, l1.maps, fun t ht => by rw [← hle _ (l1.maps ht), l1.eq t ht]; rfl⟩
  obtain ⟨m, n, hm, hn, b3, b4⟩ := l2.exists_marks hP (hR i) (hR j) hfβ
  -- the lift of the inclusion
  obtain ⟨j₀, hjd, hju, hj₀⟩ := exists_inclusion_lift hP hP' hsub
  have l4 : IsLift P₀ β (j₀ ∘ σ) := ⟨hjd.continuousOn.comp l1.cont l1.maps, fun t ht => hju (l1.maps ht), fun t ht => by rw [Function.comp_apply (f := j₀), hj₀ _ (l1.maps ht), l1.eq t ht]⟩
  obtain ⟨σ₂, l5, b5, b6⟩ := h.lift_to hP.cov (hR i) (hR j) l2 hm hn b3 b4
  obtain ⟨g, g1, g2, -⟩ := hP.cov.halfPlane.2.2.2 _ (l4.maps hhalf) _ (l5.maps hhalf) ((l4.eq _ hhalf).trans (l5.eq _ hhalf).symm)
  set J : ℂ → ℂ := g.onPlane ∘ j₀ with hJ
  have hJu : MapsTo J upper upper := fun z hz => Moebius.onPlane_im (hju hz)
  have hJd : DifferentiableOn ℂ J upper := (Branch.onPlane_diff g).comp hjd hju
  have hJP : ∀ z ∈ upper, (P₀ ∘ uncayley) (J z) = (P' ∘ uncayley) z := fun z hz => (g2 _ (hju hz)).trans (hj₀ z hz)
  have l6 : IsLift P₀ β (J ∘ σ) := ⟨hJd.continuousOn.comp l1.cont l1.maps, fun t ht => hJu (l1.maps ht), fun t ht => (hJP _ (l1.maps ht)).trans (l1.eq t ht)⟩
  have e1 : EqOn σ₂ (J ∘ σ) (Ioo 0 1) := (l6.eqOn hP.cov l5 hhalf g1).symm
  have b7 : Begins (J ∘ σ) m := b5.congr_path e1
  have b8 : Begins (J ∘ rev σ) n := b6.congr_path (rev_eqOn e1)
  -- it maps small collars of the two marks into small collars
  have key : ∀ {i : Fin k} {d : Fin k'} {q : Moebius} {τ : ℝ → ℂ}, I d = K i → Coord P₀ (Pa i) q → Begins τ q → Begins (J ∘ τ) q → Tendsto (fun t => infDist ((P' ∘ uncayley) (τ t)) (I d)) (𝓝[>] 0) (𝓝 0) → ∀ z ∈ upper, arg (q.inv.onPlane (J z)) ≤ arg (q.inv.onPlane z) := by
    intro i d q τ hdi hq h1 h2 h3
    have hs : ∀ θ, sector q θ ⊆ upper := fun θ => by rintro _ ⟨z, hz, rfl⟩; exact Moebius.onPlane_im hz.1
    have hqi : ∀ w ∈ upper, q.onPlane (q.inv.onPlane w) = w := fun w hw => by have := Moebius.onPlane_inv (g := q.inv) (z := w) hw; rwa [Moebius.inv_inv] at this
    have hcol : ∀ θ > 0, ∃ θ' > 0, ∀ z ∈ sector q θ', J z ∈ sector q θ := by
      intro θ hθ
      obtain ⟨l, r⟩ := (hR i).ring
      obtain ⟨θ₀, hθ₀, hsec⟩ := MLC.Waves.exists_sector hP.cov (hR i).cov hP.isOpen hP.conn r
      set θ₂ := min θ θ₀ with hθ₂
      have hθ₂0 : 0 < θ₂ := lt_min hθ hθ₀
      obtain ⟨ε, hε, k1⟩ := hsec θ₂ ⟨hθ₂0, min_le_right _ _⟩
      obtain ⟨θ₁, hθ₁, k2⟩ := collar_over_island (b := b) H' hP' hR hKc hKn hf he hfib hq d hε
      obtain ⟨q', hq', k3, k4⟩ := k1 (J '' sector q θ₁) (by rintro _ ⟨z, hz, rfl⟩; exact hJu (hs _ hz)) ((isPreconnected_sector _ _).image _ (hJd.continuousOn.mono (hs _))) ((sector_nonempty q hθ₁).image _) (by
        rintro _ ⟨z, hz, rfl⟩
        rw [hJP z (hs _ hz), ← hdi]; exact k2 τ h1 h3 z hz)
      obtain ⟨t, t1, t2⟩ := ((h1 θ₁ hθ₁).and (h2 θ₂ hθ₂0)).exists
      have e2 : sector q θ₂ = sector q' θ₂ := k4 q hq ⟨_, ⟨_, t1, rfl⟩, t2⟩
      exact ⟨θ₁, hθ₁, fun z hz => sector_mono q (min_le_left _ _) (by rw [e2]; exact k3 ⟨z, hz, rfl⟩)⟩
    intro w hw
    have h4 := arg_le_of_collars (j := q.inv.onPlane ∘ J ∘ q.onPlane) ((Branch.onPlane_diff q.inv).comp (hJd.comp (Branch.onPlane_diff q) fun z hz => Moebius.onPlane_im hz) fun z hz => hJu (Moebius.onPlane_im hz)) (fun z hz => Moebius.onPlane_im (hJu (Moebius.onPlane_im hz))) (fun θ hθ => by
      obtain ⟨θ', hθ', h5⟩ := hcol θ hθ
      refine ⟨θ', hθ', fun z hz hza => ?_⟩
      obtain ⟨v, ⟨hv, hva⟩, hve⟩ := h5 _ ⟨z, ⟨hz, hza⟩, rfl⟩
      show arg (q.inv.onPlane (J (q.onPlane z))) < θ
      rw [← hve, Moebius.onPlane_inv hv]; exact hva) (z := q.inv.onPlane w) (Moebius.onPlane_im hw)
    simp only [Function.comp_apply] at h4
    rwa [hqi w hw] at h4
  have k1 := key hd hm b3 b7 (hβ'.first.congr' (by filter_upwards [hI] with t ht; rw [l1.eq t ht]))
  have k2 := key hd' hn b4 b8 (hβ'.last.congr' (by filter_upwards [hI] with t ht; rw [l1.reverse.eq t ht]))
  have r1 : 0 < m.r * m.s := S.rs i.succ (Fin.succ_ne_zero i) m hm
  have r2 : 0 < n.r * n.s := S.rs j.succ (Fin.succ_ne_zero j) n hn
  have g3 : ∀ z ∈ upper, gauge (m.onLine 0) (m.p / m.r) (J z) ≤ gauge (m.onLine 0) (m.p / m.r) z := fun z hz => gauge_le r1 (hJu hz) hz (k1 z hz)
  have g4 : ∀ z ∈ upper, gauge (n.onLine 0) (n.p / n.r) (J z) ≤ gauge (n.onLine 0) (n.p / n.r) z := fun z hz => gauge_le r2 (hJu hz) hz (k2 z hz)
  -- the two marks are apart
  obtain ⟨L, hL, La, Lb⟩ := S.exists_seg (i := i.succ) (Fin.succ_ne_zero i) hm
  obtain ⟨M, hM, Ma, Mb⟩ := S.exists_seg (i := j.succ) (Fin.succ_ne_zero j) hn
  have hLM : L ≠ M := S.marks_ne (i := i.succ) (j := j.succ) (δ := f ∘ β) (Fin.succ_ne_zero i) (fun e => absurd (Fin.succ_injective _ e) hij) hL hM ⟨σ, m, n, l2, hm, hn, b3, b4, ⟨La, Lb⟩, ⟨Ma, Mb⟩⟩
  rw [← La, ← Lb] at g3
  rw [← Ma, ← Mb] at g4
  have hid : ∀ z ∈ upper, J z = z := by
    rcases (S.sep _ hL.1 _ hM.1).resolve_left hLM with h1 | h1
    · exact eq_id_of_gauges L.lt h1 M.lt hJd hJu g3 g4
    · exact eq_id_of_gauges M.lt h1 L.lt hJd hJu g4 g3
  -- so the domains are equal
  refine hYY (hsub.antisymm fun y hy => ?_)
  obtain ⟨w, hw, rfl⟩ := hP.cov.surjOn hP.isOpen hP.conn ⟨0, mem_ball_self one_pos⟩ hy
  have hu : cayley 1 w ∈ upper := (bijOn_cayley (ζ₁ := 1) norm_one).mapsTo hw
  have h1 := hJP _ hu
  rw [hid _ hu, Function.comp_apply, uncayley_cayley hw] at h1
  rw [h1]; exact hP'.cov.halfPlane.2.1 hu

end

end MLC.Waves
