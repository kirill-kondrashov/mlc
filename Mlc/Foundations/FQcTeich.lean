import Mlc.Foundations.FQcStretch
/-!
# Dilatation bookkeeping: composition, extremal dilatation and Teichmüller distance of rectangles

* `IsQCOn.comp'`: the composition of a `K₁`-quasiconformal `f : U → V` and a `K₂`-quasiconformal
  `f' : U' → V'` is `K₂ K₁`-quasiconformal on `U ∩ f⁻¹(U')`, where it is defined: the dilatation
  is submultiplicative under composition (Lehto–Virtanen, ch. I, §3; Väisälä, Cor. 13.3).
* `extremalDilatationRect a b a' b'`: the least `K` such that some `K`-quasiconformal map of a
  neighbourhood of `R = [0, a] × [0, b]` takes `R` onto `R' = [0, a'] × [0, b']` side to side
  (the extremal dilatation of the marked rectangles). **`extremalDilatationRect_eq`**: it equals
  `max (m'/m) (m/m')` (Grötzsch), and the infimum is attained by the stretch.
* `teichDistRect`: the Teichmüller distance `½ log K_ext` of marked rectangles;
  `teichDistRect_eq`: it equals `½ |log (m'/m)|`; `teichDistRect_triangle`: the triangle inequality,
  and `teichDistRect_self`, `teichDistRect_comm`; `exp_two_teichDistRect_le` and
  `exists_mem_rectDilatations_le_exp`: every map has constant `≥ e^{2 d_T}`, and `d_T ≤ D` gives a
  map with constant `≤ e^{2D}`.
* `IsQCOn.one_le`: the constant of a quasiconformal map of a nonempty open set is at least `1`.

The pull-back of a quasiconformal map through a holomorphic covering (for example `z ↦ z^d` on
annuli) is not formalized here.
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Topology NNReal MLC.Research

noncomputable section

namespace IsQCOn

/-- **Composition where defined**: a `K₁`-quasiconformal `f : U → V` followed by a
`K₂`-quasiconformal `f' : U' → V'` is `K₂ K₁`-quasiconformal from `U ∩ f⁻¹(U')` onto
`f' (V ∩ U')`. -/
theorem comp' {U V U' V' : Set ℂ} {f g f' g' : ℂ → ℂ} {K₁ K₂ : ℝ≥0} (h₁ : IsQCOn U V f g K₁)
    (h₂ : IsQCOn U' V' f' g' K₂) :
    IsQCOn (U ∩ f ⁻¹' U') (f' '' (V ∩ U')) (f' ∘ f) (g ∘ g') (K₂ * K₁) := by
  have hO : IsOpen (U ∩ f ⁻¹' U') :=
    h₁.continuousOn.isOpen_inter_preimage h₁.isOpen_source h₂.isOpen_source
  have hr₁ := h₁.restrict hO inter_subset_left
  have himg : f '' (U ∩ f ⁻¹' U') = V ∩ U' := by
    ext w
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨h₁.mapsTo hz, hz'⟩
    · rintro ⟨hw, hw'⟩
      refine ⟨g w, ⟨h₁.mapsTo_inv hw, ?_⟩, h₁.right_inv w hw⟩
      rw [mem_preimage, h₁.right_inv w hw]
      exact hw'
  rw [himg] at hr₁
  have hr₂ := h₂.restrict (h₁.isOpen_target.inter h₂.isOpen_source) inter_subset_right
  exact hr₁.comp hr₂

/-- **The constant of a quasiconformal map is at least `1`** (on a nonempty open set): a small
closed square `Q ⊆ U` gives `0 < M(Δ_Q) < ∞` and `M(Δ_Q) ≤ K M(f Δ_Q) ≤ K² M(Δ_Q)`. -/
theorem one_le {U V : Set ℂ} {f g : ℂ → ℂ} {K : ℝ≥0} (h : IsQCOn U V f g K) (hne : U.Nonempty) :
    1 ≤ K := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h.isOpen_source z hz
  set δ := ε / 4
  have hδ : 0 < δ := by positivity
  have hQ : closedRect (z.re - δ) (z.re + δ) (z.im - δ) (z.im + δ) ⊆ U := by
    intro w ⟨⟨h1, h2⟩, h3, h4⟩
    refine hball (mem_ball_iff_norm.2 ?_)
    calc ‖w - z‖ ≤ |(w - z).re| + |(w - z).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ δ + δ := by
          gcongr
          · rw [Complex.sub_re, abs_le]; constructor <;> linarith
          · rw [Complex.sub_im, abs_le]; constructor <;> linarith
      _ < ε := by simp only [δ]; linarith
  set Γ := rectFamily (z.re - δ) (z.re + δ) (z.im - δ) (z.im + δ)
  have hΓ : FamilyIn Γ U := fun γ hγ => hγ.2.1.trans hQ
  have hM : modulus Γ = ENNReal.ofReal (((z.im + δ) - (z.im - δ)) / ((z.re + δ) - (z.re - δ))) :=
    modulus_rectFamily (by linarith) (by linarith)
  have hpos : 0 < modulus Γ := by
    rw [hM]
    refine ENNReal.ofReal_pos.2 (div_pos ?_ ?_) <;> linarith
  have hfin : modulus Γ ≠ ⊤ := by rw [hM]; exact ENNReal.ofReal_ne_top
  have h1 := h.modulus_le_mul_modulus_image hΓ
  have h2 := h.modulus_image_le Γ hΓ
  have h3 : modulus Γ ≤ ((K * K : ℝ≥0) : ℝ≥0∞) * modulus Γ := by
    calc modulus Γ ≤ K * modulus (imageFamily f Γ) := h1
      _ ≤ K * (K * modulus Γ) := by gcongr
      _ = ((K * K : ℝ≥0) : ℝ≥0∞) * modulus Γ := by rw [ENNReal.coe_mul, mul_assoc]
  have h4 : (1 : ℝ≥0∞) ≤ ((K * K : ℝ≥0) : ℝ≥0∞) := by
    have h3' : 1 * modulus Γ ≤ ((K * K : ℝ≥0) : ℝ≥0∞) * modulus Γ := by rwa [one_mul]
    exact (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).1 h3'
  have h5 : (1 : ℝ≥0) ≤ K * K := by exact_mod_cast h4
  by_contra hlt
  push_neg at hlt
  have : K * K < 1 := by
    calc K * K ≤ K * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact hlt
  exact absurd h5 (not_le.2 this)

end IsQCOn

/-- The quasiconformal maps of a neighbourhood of `[0, a] × [0, b]` onto `[0, a'] × [0, b']` that
respect the vertical sides, recorded by their constants. -/
def rectDilatations (a b a' b' : ℝ) : Set ℝ≥0 :=
  {K | ∃ (U V : Set ℂ) (f g : ℂ → ℂ), IsQCOn U V f g K ∧ closedRect 0 a 0 b ⊆ U ∧
    f '' closedRect 0 a 0 b = closedRect 0 a' 0 b' ∧
    f '' leftSide 0 a 0 b = leftSide 0 a' 0 b' ∧ f '' rightSide 0 a 0 b = rightSide 0 a' 0 b'}

/-- The extremal dilatation between the marked rectangles `[0, a] × [0, b]` and
`[0, a'] × [0, b']`. -/
def extremalDilatationRect (a b a' b' : ℝ) : ℝ≥0 := sInf (rectDilatations a b a' b')

/-- **The extremal dilatation of marked rectangles is attained by the stretch** and equals
`max (m'/m) (m/m')`, `m = b/a`, `m' = b'/a'`. -/
theorem isLeast_rectDilatations {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') :
    IsLeast (rectDilatations a b a' b') (stretchConst (a' / a) (b' / b)) := by
  obtain ⟨hlow, hst, hR, hl, hr, hK⟩ := grotzsch_extremal ha hb ha' hb'
  refine ⟨⟨univ, univ, _, _, hst, subset_univ _, hR, hl, hr⟩, ?_⟩
  rintro K ⟨U, V, f, g, h, hU, hfR, hfl, hfr⟩
  rw [← NNReal.coe_le_coe, hK]
  exact hlow U V f g K h hU hfR hfl hfr

theorem extremalDilatationRect_eq {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') :
    (extremalDilatationRect a b a' b' : ℝ) = max ((b' / a') / (b / a)) ((b / a) / (b' / a')) := by
  rw [extremalDilatationRect, (isLeast_rectDilatations ha hb ha' hb').csInf_eq]
  exact (grotzsch_extremal ha hb ha' hb').2.2.2.2.2

/-- The Teichmüller distance `½ log K_ext` between the marked rectangles. -/
def teichDistRect (a b a' b' : ℝ) : ℝ := (1 / 2) * Real.log (extremalDilatationRect a b a' b')

lemma log_max_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (max (y / x) (x / y)) = |Real.log y - Real.log x| := by
  rcases le_total x y with h | h
  · have h1 : x / y ≤ y / x := by rw [div_le_div_iff₀ hy hx]; nlinarith
    rw [max_eq_left h1, Real.log_div hy.ne' hx.ne',
      abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hx h))]
  · have h1 : y / x ≤ x / y := by rw [div_le_div_iff₀ hx hy]; nlinarith
    rw [max_eq_right h1, Real.log_div hx.ne' hy.ne',
      abs_of_nonpos (sub_nonpos.2 (Real.log_le_log hy h)), neg_sub]

/-- **The Teichmüller distance of rectangles** is `½ |log m' - log m|`. -/
theorem teichDistRect_eq {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') :
    teichDistRect a b a' b' = (1 / 2) * |Real.log (b' / a') - Real.log (b / a)| := by
  rw [teichDistRect, extremalDilatationRect_eq ha hb ha' hb',
    log_max_div (div_pos hb ha) (div_pos hb' ha')]

theorem teichDistRect_self {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : teichDistRect a b a b = 0 := by
  rw [teichDistRect_eq ha hb ha hb]; simp

theorem teichDistRect_comm {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') : teichDistRect a b a' b' = teichDistRect a' b' a b := by
  rw [teichDistRect_eq ha hb ha' hb', teichDistRect_eq ha' hb' ha hb, abs_sub_comm]

/-- **Triangle inequality** for the Teichmüller distance of marked rectangles. -/
theorem teichDistRect_triangle {a b a' b' a'' b'' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') (ha'' : 0 < a'') (hb'' : 0 < b'') :
    teichDistRect a b a'' b'' ≤ teichDistRect a b a' b' + teichDistRect a' b' a'' b'' := by
  rw [teichDistRect_eq ha hb ha'' hb'', teichDistRect_eq ha hb ha' hb',
    teichDistRect_eq ha' hb' ha'' hb'', ← mul_add]
  gcongr
  calc |Real.log (b'' / a'') - Real.log (b / a)|
      = |(Real.log (b' / a') - Real.log (b / a)) + (Real.log (b'' / a'') - Real.log (b' / a'))| := by
        ring_nf
    _ ≤ _ := abs_add_le _ _

/-- A quasiconformal map between marked rectangles has constant at least `exp (2 d_T)`. -/
theorem exp_two_teichDistRect_le {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') {K : ℝ≥0} (hK : K ∈ rectDilatations a b a' b') :
    Real.exp (2 * teichDistRect a b a' b') ≤ K := by
  have hpos : (0 : ℝ) < extremalDilatationRect a b a' b' := by
    rw [extremalDilatationRect_eq ha hb ha' hb']
    exact (div_pos (div_pos hb' ha') (div_pos hb ha)).trans_le (le_max_left _ _)
  rw [teichDistRect, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
    Real.exp_log hpos]
  exact_mod_cast csInf_le (OrderBot.bddBelow _) hK

/-- **A Teichmüller distance bound gives a conjugacy of controlled dilatation**: if
`d_T ≤ D`, some quasiconformal map between the marked rectangles (the stretch) has constant at most
`exp (2D)`. -/
theorem exists_mem_rectDilatations_le_exp {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha' : 0 < a') (hb' : 0 < b') {D : ℝ} (hD : teichDistRect a b a' b' ≤ D) :
    ∃ K ∈ rectDilatations a b a' b', (K : ℝ) ≤ Real.exp (2 * D) := by
  have hleast := isLeast_rectDilatations ha hb ha' hb'
  refine ⟨_, hleast.1, ?_⟩
  have hpos : (0 : ℝ) < extremalDilatationRect a b a' b' := by
    rw [extremalDilatationRect_eq ha hb ha' hb']
    exact (div_pos (div_pos hb' ha') (div_pos hb ha)).trans_le (le_max_left _ _)
  have hext : (stretchConst (a' / a) (b' / b) : ℝ) = extremalDilatationRect a b a' b' := by
    rw [extremalDilatationRect, hleast.csInf_eq]
  rw [hext, ← Real.exp_log hpos]
  refine Real.exp_le_exp.2 ?_
  have : Real.log (extremalDilatationRect a b a' b') = 2 * teichDistRect a b a' b' := by
    rw [teichDistRect]; ring
  rw [this]
  linarith

end

end MLC.Foundations.Qc
