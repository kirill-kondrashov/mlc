import Mlc.Foundations.FWindJordanCore
/-!
# The separation half of the Jordan curve theorem

**Theorem `jordan_curve_not_isPreconnected`.** If `Γ : [0,1] → ℂ` is a Jordan curve (continuous,
`Γ 0 = Γ 1`, injective on `[0,1)`), then `ℂ ∖ Γ` is not connected.

Proof: choose `a = Γ s₁`, `b = Γ s₂` (`s₁ < s₂` in `[0,1)`) at maximal distance, and the complex
affine map `φ` with `φ a = -1`, `φ b = 1`; it maps `Γ` into the lens `{|z ∓ 1| ≤ 2}`. The curve
splits into the arcs `Γ|[s₁, s₂]` and `Γ|[s₂, 1] · Γ|[0, s₁]`, which meet only at `a, b`; apply
`jordan_normalized` (Maehara's argument with the interleaved chords lemma).

The other half of the theorem (exactly two components, each with boundary `Γ`) comes from Tau Ceti, in
`FWindJordanFull.lean`.
-/

open Complex Set Topology Metric Function
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

section wrap

variable (Γ : C(𝕀, ℂ)) (hloop : Γ 0 = Γ 1)

/-- The loop as a path from `Γ 0` to itself. -/
def loopPath : Path (Γ 0) (Γ 0) := ⟨Γ, rfl, hloop.symm⟩

/-- The periodic-like extension of the loop to `[0, 2]`: `Γ x` on `[0,1]`, `Γ (x - 1)` after. -/
def wrapFun (x : ℝ) : ℂ :=
  if x ≤ 1 then (loopPath Γ hloop).extend x else (loopPath Γ hloop).extend (x - 1)

theorem continuous_wrapFun : Continuous (wrapFun Γ hloop) := by
  refine Continuous.if_le (loopPath Γ hloop).continuous_extend
    ((loopPath Γ hloop).continuous_extend.comp (continuous_id.sub continuous_const))
    continuous_id continuous_const (fun x hx => ?_)
  rw [hx, sub_self, Path.extend_one, Path.extend_zero]

theorem wrapFun_of_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    wrapFun Γ hloop x = Γ ⟨x, h0, h1⟩ := by
  rw [wrapFun, ite_eq_left h1, Path.extend_apply]; rfl

theorem wrapFun_of_gt {x : ℝ} (h1 : 1 < x) (h2 : x ≤ 2) :
    wrapFun Γ hloop x = Γ ⟨x - 1, by linarith, by linarith⟩ := by
  rw [wrapFun, ite_eq_right (not_le.mpr h1), Path.extend_apply]; rfl

variable {s₁ s₂ : 𝕀}

/-- The arc of the loop from `Γ s₂` through `Γ 1 = Γ 0` to `Γ s₁`. -/
def wrapPath : Path (Γ s₂) (Γ s₁) where
  toFun u := wrapFun Γ hloop (s₂ + u * (1 + s₁ - s₂))
  continuous_toFun := (continuous_wrapFun Γ hloop).comp (by fun_prop)
  source' := by
    simp only [Set.Icc.coe_zero, zero_mul, add_zero]
    rw [wrapFun_of_le Γ hloop s₂.2.1 s₂.2.2]
  target' := by
    simp only [Set.Icc.coe_one, one_mul]
    rw [show (s₂ : ℝ) + (1 + s₁ - s₂) = 1 + s₁ by ring]
    rcases s₁.2.1.eq_or_lt with h | h
    · rw [← h, add_zero, wrapFun_of_le Γ hloop zero_le_one le_rfl]
      rw [show s₁ = 0 from Subtype.ext h.symm, hloop]; rfl
    · rw [wrapFun_of_gt Γ hloop (by linarith) (by linarith [s₁.2.2])]
      congr 1; ext; simp

theorem wrapPath_apply (u : 𝕀) :
    wrapPath Γ hloop (s₁ := s₁) (s₂ := s₂) u = wrapFun Γ hloop (s₂ + u * (1 + s₁ - s₂)) := rfl

/-- The only coincidences of the wrapped arc with `Γ|[s₁, s₂]` are at `Γ s₁`, `Γ s₂`. -/
theorem wrap_key (h12 : (s₁ : ℝ) < s₂) (h2 : (s₂ : ℝ) < 1) (hinj : InjOn Γ (Ico 0 1)) {x : ℝ} (hx1 : (s₂ : ℝ) ≤ x)
    (hx2 : x ≤ 1 + s₁) {v : 𝕀} (hv1 : (s₁ : ℝ) ≤ v) (hv2 : (v : ℝ) ≤ s₂)
    (h : wrapFun Γ hloop x = Γ v) :
    ((v : ℝ) = s₁ ∧ x = 1 + s₁) ∨ ((v : ℝ) = s₂ ∧ x = s₂) := by
  have hvI : v ∈ Ico (0 : 𝕀) 1 := ⟨v.2.1, Subtype.mk_lt_mk.mpr (by linarith)⟩
  rcases lt_trichotomy x 1 with hx | hx | hx
  · rw [wrapFun_of_le Γ hloop (by linarith [s₂.2.1]) hx.le] at h
    have := congrArg Subtype.val (hinj ⟨Subtype.mk_le_mk.mpr (by linarith [s₂.2.1]),
      Subtype.mk_lt_mk.mpr hx⟩ hvI h)
    simp only at this
    right; constructor <;> linarith
  · subst hx
    rw [wrapFun_of_le Γ hloop zero_le_one le_rfl] at h
    have h' : Γ 0 = Γ v := by rw [hloop]; exact h
    have := congrArg Subtype.val (hinj ⟨le_rfl, zero_lt_one⟩ hvI h')
    simp only [Set.Icc.coe_zero] at this
    left; constructor <;> linarith [s₁.2.1]
  · rw [wrapFun_of_gt Γ hloop hx (by linarith [s₁.2.2])] at h
    have := congrArg Subtype.val (hinj ⟨Subtype.mk_le_mk.mpr (by linarith),
      Subtype.mk_lt_mk.mpr (by linarith [s₁.2.2])⟩ hvI h)
    simp only at this
    left; constructor <;> linarith

end wrap

/-- **The Jordan curve theorem, separation half**: the complement of a Jordan curve in the plane
is not connected. -/
theorem jordan_curve_not_isPreconnected (Γ : C(𝕀, ℂ)) (hloop : Γ 0 = Γ 1)
    (hinj : InjOn Γ (Ico 0 1)) : ¬ IsPreconnected (range Γ)ᶜ := by
  -- a diameter
  obtain ⟨⟨u₁, u₂⟩, -, hmax⟩ := (isCompact_univ (X := 𝕀 × 𝕀)).exists_isMaxOn univ_nonempty
    (f := fun p : 𝕀 × 𝕀 => ‖Γ p.1 - Γ p.2‖)
    (((Γ.continuous.comp continuous_fst).sub (Γ.continuous.comp continuous_snd)).norm.continuousOn)
  have hdiam : ∀ s t, ‖Γ s - Γ t‖ ≤ ‖Γ u₁ - Γ u₂‖ := fun s t => hmax (mem_univ (s, t))
  -- representatives in `[0, 1)`
  let r : 𝕀 → 𝕀 := fun u => if u = 1 then 0 else u
  have hr : ∀ u, Γ (r u) = Γ u := fun u => by
    simp only [r]; split_ifs with h
    · rw [h, hloop]
    · rfl
  have hrI : ∀ u, r u ∈ Ico (0 : 𝕀) 1 := fun u => by
    simp only [r]; split_ifs with h
    · exact ⟨le_rfl, zero_lt_one⟩
    · exact ⟨u.2.1, lt_of_le_of_ne u.2.2 h⟩
  have hhalf : (⟨1 / 2, by norm_num, by norm_num⟩ : 𝕀) ∈ Ico (0 : 𝕀) 1 :=
    ⟨Subtype.mk_le_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩
  have hab : Γ u₁ ≠ Γ u₂ := by
    intro h
    have := hdiam 0 ⟨1 / 2, by norm_num, by norm_num⟩
    rw [h, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero] at this
    have := congrArg Subtype.val (hinj ⟨le_rfl, zero_lt_one⟩ hhalf this)
    norm_num at this
  have hne : r u₁ ≠ r u₂ := fun h => hab (by rw [← hr u₁, ← hr u₂, h])
  -- order the endpoints
  obtain ⟨s₁, s₂, h12, hs₁I, hs₂I, hdiam'⟩ : ∃ s₁ s₂ : 𝕀, (s₁ : ℝ) < s₂ ∧ s₁ ∈ Ico (0 : 𝕀) 1 ∧
      s₂ ∈ Ico (0 : 𝕀) 1 ∧ ∀ s t, ‖Γ s - Γ t‖ ≤ ‖Γ s₁ - Γ s₂‖ := by
    rcases lt_or_gt_of_ne (fun h => hne (Subtype.ext h)) with h | h
    · exact ⟨r u₁, r u₂, h, hrI _, hrI _, fun s t => by rw [hr, hr]; exact hdiam s t⟩
    · exact ⟨r u₂, r u₁, h, hrI _, hrI _, fun s t => by
        rw [hr, hr, norm_sub_rev (Γ u₂)]; exact hdiam s t⟩
  have h2 : (s₂ : ℝ) < 1 := Subtype.mk_lt_mk.mp hs₂I.2
  set a := Γ s₁ with ha
  set b := Γ s₂ with hb
  have hab' : a ≠ b := fun h => by
    have := congrArg Subtype.val (hinj hs₁I hs₂I h); linarith
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab'.symm
  -- the affine normalization
  let φ : ℂ → ℂ := fun z => (2 * z - (a + b)) / (b - a)
  have hφc : Continuous φ := by fun_prop
  have hφa : φ a = -1 := by simp only [φ]; field_simp; ring
  have hφb : φ b = 1 := by simp only [φ]; field_simp; ring
  have hφinj : Injective φ := fun z w h => by
    simp only [φ] at h
    rw [div_left_inj₀ hba] at h
    linear_combination h / 2
  have hφlens : ∀ t, φ (Γ t) ∈ lens := by
    intro t
    have hn : 0 < ‖b - a‖ := norm_pos_iff.mpr hba
    have e1 : φ (Γ t) - 1 = 2 * (Γ t - b) / (b - a) := by simp only [φ]; field_simp; ring
    have e2 : φ (Γ t) + 1 = 2 * (Γ t - a) / (b - a) := by simp only [φ]; field_simp; ring
    refine ⟨?_, ?_⟩
    · rw [e1, norm_div, norm_mul, div_le_iff₀ hn]
      have := hdiam' t s₂; rw [norm_sub_rev a b] at this; norm_num; linarith
    · rw [e2, norm_div, norm_mul, div_le_iff₀ hn]
      have := hdiam' t s₁; rw [norm_sub_rev a b] at this; norm_num; linarith
  -- the two arcs
  let B₁ : Path a b := subpath (loopPath Γ hloop) s₁ s₂
  let B₂ : Path b a := wrapPath Γ hloop (s₁ := s₁) (s₂ := s₂)
  let J₁ : Path (-1 : ℂ) 1 := (B₁.map hφc).cast hφa.symm hφb.symm
  let J₂ : Path (-1 : ℂ) 1 := (B₂.symm.map hφc).cast hφa.symm hφb.symm
  have hJ₁ : ∀ u : 𝕀, ∃ p : 𝕀, (p : ℝ) = s₁ + u * (s₂ - s₁) ∧ J₁ u = φ (Γ p) :=
    fun u => ⟨_, rfl, rfl⟩
  have hJ₂ : ∀ u, J₂ u = φ (wrapFun Γ hloop (s₂ + (unitInterval.symm u : ℝ) * (1 + s₁ - s₂))) :=
    fun u => rfl
  have hB₁param : ∀ u : 𝕀, (s₁ : ℝ) ≤ s₁ + u * (s₂ - s₁) ∧ (s₁ : ℝ) + u * (s₂ - s₁) ≤ s₂ :=
    fun u => ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  have hB₂param : ∀ u : 𝕀, (s₂ : ℝ) ≤ s₂ + (unitInterval.symm u : ℝ) * (1 + s₁ - s₂) ∧
      (s₂ : ℝ) + (unitInterval.symm u : ℝ) * (1 + s₁ - s₂) ≤ 1 + s₁ := fun u => by
    have hy := (unitInterval.symm u).2
    have hden : (0 : ℝ) < 1 + s₁ - s₂ := by linarith [s₁.2.1]
    have e1 := mul_nonneg hy.1 hden.le
    have e2 := mul_le_mul_of_nonneg_right hy.2 hden.le
    constructor <;> linarith
  -- `EndsOnly`
  have hE₁ : EndsOnly J₁ := by
    intro u hu
    obtain ⟨p, hp, hJu⟩ := hJ₁ u
    rw [hJu] at hu
    have hpI : p ∈ Ico (0 : 𝕀) 1 :=
      ⟨p.2.1, Subtype.mk_lt_mk.mpr (by rw [hp]; nlinarith [u.2.2])⟩
    rcases hu with hu | hu
    · rw [← hφb] at hu
      have := congrArg Subtype.val (hinj hpI hs₂I (hφinj hu))
      rw [hp] at this
      right; apply Subtype.ext; simp only [Set.Icc.coe_one]
      have : (u : ℝ) * (s₂ - s₁) = 1 * (s₂ - s₁) := by linarith
      exact mul_right_cancel₀ (by linarith) this
    · rw [← hφa] at hu
      have := congrArg Subtype.val (hinj hpI hs₁I (hφinj hu))
      rw [hp] at this
      left; apply Subtype.ext; simp only [Set.Icc.coe_zero]
      have : (u : ℝ) * (s₂ - s₁) = 0 * (s₂ - s₁) := by linarith
      exact mul_right_cancel₀ (by linarith) this
  have hE₂ : EndsOnly J₂ := by
    intro u hu
    rw [hJ₂] at hu
    obtain ⟨hx1, hx2⟩ := hB₂param u
    have hden : (0 : ℝ) < 1 + s₁ - s₂ := by linarith [s₁.2.1]
    rcases hu with hu | hu
    · rw [← hφb] at hu
      rcases wrap_key Γ hloop h12 h2 hinj hx1 hx2 (v := s₂) h12.le le_rfl (hφinj hu) with
        h | h
      · linarith [h.1]
      · right
        have h' : ((unitInterval.symm u : 𝕀) : ℝ) * (1 + s₁ - s₂) = 0 := by linarith [h.2]
        have h'' : ((unitInterval.symm u : 𝕀) : ℝ) = 0 :=
          (mul_eq_zero.mp h').resolve_right hden.ne'
        apply Subtype.ext
        simp only [unitInterval.coe_symm_eq] at h''
        simp only [Set.Icc.coe_one]; linarith
    · rw [← hφa] at hu
      rcases wrap_key Γ hloop h12 h2 hinj hx1 hx2 (v := s₁) le_rfl h12.le (hφinj hu) with
        h | h
      · left
        have h' : ((unitInterval.symm u : 𝕀) : ℝ) * (1 + s₁ - s₂) = 1 * (1 + s₁ - s₂) := by
          linarith [h.2]
        have h'' := mul_right_cancel₀ hden.ne' h'
        apply Subtype.ext
        simp only [unitInterval.coe_symm_eq] at h''
        simp only [Set.Icc.coe_zero]; linarith
      · linarith [h.1]
  -- meeting only at `±1`
  have hmeet : ∀ s t, J₁ s = J₂ t → J₁ s = 1 ∨ J₁ s = -1 := by
    intro s t hst
    obtain ⟨p, hp, hJs⟩ := hJ₁ s
    rw [hJs, hJ₂] at hst
    obtain ⟨hx1, hx2⟩ := hB₂param t
    obtain ⟨hv1, hv2⟩ := hB₁param s
    rw [← hp] at hv1 hv2
    rcases wrap_key Γ hloop h12 h2 hinj hx1 hx2 (v := p) hv1 hv2 (hφinj hst).symm with
      h | h
    · right
      rw [hJs, ← hφa, show p = s₁ from Subtype.ext h.1]
    · left
      rw [hJs, ← hφb, show p = s₂ from Subtype.ext h.1]
  -- the image of the curve is the union of the arcs
  have hrange : φ '' range Γ = range J₁ ∪ range J₂ := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      by_cases hw1 : (s₁ : ℝ) ≤ w ∧ (w : ℝ) ≤ s₂
      · left
        set u : 𝕀 := ⟨((w : ℝ) - s₁) / (s₂ - s₁), div_nonneg (by linarith [hw1.1]) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith [hw1.2])⟩ with hu
        obtain ⟨p, hp, hJu⟩ := hJ₁ u
        refine ⟨u, ?_⟩
        have hd : (s₂ : ℝ) - s₁ ≠ 0 := (sub_pos.mpr h12).ne'
        rw [hJu]; congr 2; apply Subtype.ext; rw [hp, hu]; simp only
        rw [div_mul_cancel₀ _ hd]; ring
      · right
        push Not at hw1
        have hden : (0 : ℝ) < 1 + s₁ - s₂ := by linarith [s₁.2.1]
        by_cases hw2 : (s₂ : ℝ) ≤ w
        · -- `x = w`
          have hu0 : 0 ≤ ((w : ℝ) - s₂) / (1 + s₁ - s₂) := div_nonneg (by linarith) hden.le
          have hu1 : ((w : ℝ) - s₂) / (1 + s₁ - s₂) ≤ 1 :=
            (div_le_one hden).mpr (by linarith [w.2.2, s₁.2.1])
          refine ⟨unitInterval.symm ⟨_, hu0, hu1⟩, ?_⟩
          rw [hJ₂, unitInterval.symm_symm]
          simp only
          rw [show (s₂ : ℝ) + ((w : ℝ) - s₂) / (1 + s₁ - s₂) * (1 + s₁ - s₂) = w by
            field_simp; ring, wrapFun_of_le Γ hloop w.2.1 w.2.2]
        · -- `x = w + 1`
          push Not at hw2
          have hws : (w : ℝ) < s₁ := by
            by_contra h; push Not at h; exact absurd (hw1 h) (not_lt.mpr hw2.le)
          have hu0 : 0 ≤ ((w : ℝ) + 1 - s₂) / (1 + s₁ - s₂) :=
            div_nonneg (by linarith [w.2.1]) hden.le
          have hu1 : ((w : ℝ) + 1 - s₂) / (1 + s₁ - s₂) ≤ 1 :=
            (div_le_one hden).mpr (by linarith)
          refine ⟨unitInterval.symm ⟨_, hu0, hu1⟩, ?_⟩
          rw [hJ₂, unitInterval.symm_symm]
          simp only
          rw [show (s₂ : ℝ) + ((w : ℝ) + 1 - s₂) / (1 + s₁ - s₂) * (1 + s₁ - s₂) = w + 1 by
            field_simp; ring]
          rcases w.2.1.eq_or_lt with h0 | h0
          · rw [wrapFun_of_le Γ hloop (by linarith) (by linarith)]
            congr 1
            rw [show (⟨(w : ℝ) + 1, by linarith, by linarith⟩ : 𝕀) = 1 from
              Subtype.ext (by simp only [Set.Icc.coe_one]; linarith), ← hloop,
              show w = 0 from Subtype.ext h0.symm]
          · rw [wrapFun_of_gt Γ hloop (by linarith) (by linarith [w.2.2])]
            congr 2; apply Subtype.ext; simp
    · rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · obtain ⟨p, -, hJu⟩ := hJ₁ u
        exact ⟨_, ⟨p, rfl⟩, hJu.symm⟩
      · rw [hJ₂]
        obtain ⟨hx1, hx2⟩ := hB₂param u
        set x := (s₂ : ℝ) + (unitInterval.symm u : ℝ) * (1 + s₁ - s₂)
        by_cases hx : x ≤ 1
        · rw [wrapFun_of_le Γ hloop (by linarith [s₂.2.1]) hx]
          exact ⟨_, ⟨_, rfl⟩, rfl⟩
        · rw [wrapFun_of_gt Γ hloop (not_le.mp hx) (by linarith [s₁.2.2])]
          exact ⟨_, ⟨_, rfl⟩, rfl⟩
  -- transfer
  intro hconn
  have himg : IsPreconnected (φ '' (range Γ)ᶜ) := hconn.image φ hφc.continuousOn
  have hsurj : Surjective φ := fun w => ⟨((b - a) * w + (a + b)) / 2, by
    simp only [φ]; field_simp; ring⟩
  have hset : φ '' (range Γ)ᶜ = (range J₁ ∪ range J₂)ᶜ := by
    rw [image_compl_eq ⟨hφinj, hsurj⟩, hrange]
  rw [hset] at himg
  exact jordan_normalized J₁ J₂ hE₁ hE₂ (fun t => by
      obtain ⟨p, -, hJt⟩ := hJ₁ t; rw [hJt]; exact hφlens p)
    (fun t => by
      rw [hJ₂]
      obtain ⟨hx1, hx2⟩ := hB₂param t
      by_cases hx : (s₂ : ℝ) + (unitInterval.symm t : ℝ) * (1 + s₁ - s₂) ≤ 1
      · rw [wrapFun_of_le Γ hloop (by linarith [s₂.2.1]) hx]; exact hφlens _
      · rw [wrapFun_of_gt Γ hloop (not_le.mp hx) (by linarith [s₁.2.2])]; exact hφlens _)
    hmeet himg

/-- **The Jordan curve theorem, separation half** (connectedness form): the complement of a
Jordan curve is not connected. -/
theorem jordan_curve_not_isConnected (Γ : C(𝕀, ℂ)) (hloop : Γ 0 = Γ 1)
    (hinj : InjOn Γ (Ico 0 1)) : ¬ IsConnected (range Γ)ᶜ :=
  fun h => jordan_curve_not_isPreconnected Γ hloop hinj h.isPreconnected

/-- **A full set with empty interior contains no Jordan curve** (register R210(a), first claim):
if `ℂ ∖ K` is nonempty and connected and `K` has empty interior, no Jordan curve lies in `K`
(it would enclose a nonempty open subset of `K`). -/
theorem not_range_subset_of_interior_eq_empty {K : Set ℂ} (hK : IsPreconnected Kᶜ)
    (hKne : Kᶜ.Nonempty) (hint : interior K = ∅) (Γ : C(𝕀, ℂ)) (hloop : Γ 0 = Γ 1)
    (hinj : InjOn Γ (Ico 0 1)) : ¬ range Γ ⊆ K := by
  intro hΓK
  apply jordan_curve_not_isPreconnected Γ hloop hinj
  obtain ⟨z, hz⟩ := hKne
  have hJc : IsClosed (range Γ) := (isCompact_range Γ.continuous).isClosed
  have hzJ : z ∈ (range Γ)ᶜ := fun h => hz (hΓK h)
  have hKsub : Kᶜ ⊆ connectedComponentIn (range Γ)ᶜ z :=
    hK.subset_connectedComponentIn hz (compl_subset_compl.mpr hΓK)
  have heq : (range Γ)ᶜ = connectedComponentIn (range Γ)ᶜ z := by
    refine Subset.antisymm (fun y hy => ?_) (connectedComponentIn_subset _ _)
    have hWo : IsOpen (connectedComponentIn (range Γ)ᶜ y) :=
      hJc.isOpen_compl.connectedComponentIn
    by_cases hW : ∃ w ∈ connectedComponentIn (range Γ)ᶜ y, w ∉ K
    · obtain ⟨w, hwy, hwK⟩ := hW
      have hwz := hKsub hwK
      rw [connectedComponentIn_eq hwz, ← connectedComponentIn_eq hwy]
      exact mem_connectedComponentIn hy
    · push Not at hW
      have : y ∈ interior K :=
        interior_maximal (fun w hw => hW w hw) hWo |> fun h => h (mem_connectedComponentIn hy)
      rw [hint] at this
      exact absurd this (notMem_empty y)
  rw [heq]
  exact isPreconnected_connectedComponentIn

end MLC.Foundations.Wind
