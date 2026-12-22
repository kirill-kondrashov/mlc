import Mathlib
import Mlc.Foundations.FDynSnailRegion
/-!
# An invariant region for a near-translation with an invariant proper path
(topological half of the Snail Lemma, part 2)

In logarithmic coordinates `ζ = log w` the local inverse of a holomorphic germ with multiplier
`e^{ic}` of modulus `1` is a near-translation `F ζ ≈ ζ + ic`, injective on a left half-plane
`{Re < X0}`.  A path `P` with `F (P t) = P (t+1)`, `Im P → ∞`, `Re P → -∞` cuts out the region
`V0` of points to the left of it above the level `Y*`; `snail_log` shows that `V0` is open, `F`-
invariant, contains a whole window `{Re < -R, y0 < Im < y0 + 7}` (which covers a punctured disc
after `exp`), and that every `F`-orbit in `V0` has `Re → -∞`.
-/

open Complex Set Topology Filter

noncomputable section

namespace MLC.Quadratic

theorem snail_log {X0 c : ℝ} (hc : 0 < c) {F : ℂ → ℂ}
    (hFc : ContinuousOn F {ζ | ζ.re < X0}) (hFinj : InjOn F {ζ | ζ.re < X0})
    (hFt : ∀ ζ : ℂ, ζ.re < X0 → ‖F ζ - (ζ + c * I)‖ ≤ min (c / 2) 1)
    {P : ℝ → ℂ} {ta : ℝ} (hP : ContinuousOn P (Ici ta))
    (hPH : ∀ t, ta ≤ t → (P t).re < X0 - 2)
    (hPF : ∀ t, ta ≤ t → P (t + 1) = F (P t))
    (hIm : Tendsto (fun t => (P t).im) atTop atTop)
    (hRe : Tendsto (fun t => (P t).re) atTop atBot) :
    ∃ V0 : Set ℂ, IsOpen V0 ∧ (∀ ζ ∈ V0, ζ.re < X0) ∧ (∀ ζ ∈ V0, F ζ ∈ V0) ∧
      (∃ R y0 : ℝ, {ζ : ℂ | ζ.re < -R ∧ y0 < ζ.im ∧ ζ.im < y0 + 7} ⊆ V0) ∧
      (∀ ζ ∈ V0, Tendsto (fun n : ℕ => (F^[n] ζ).re) atTop atBot) := by
  -- one step of `F`
  have hκ1 : min (c / 2) 1 ≤ c / 2 := min_le_left _ _
  have hκ2 : min (c / 2) 1 ≤ 1 := min_le_right _ _
  have hFre : ∀ ζ : ℂ, ζ.re < X0 → (F ζ).re ≤ ζ.re + 1 := fun ζ hζ => by
    have h := (Complex.abs_re_le_norm (F ζ - (ζ + c * I))).trans (hFt ζ hζ)
    have h2 := (abs_le.1 h).2
    simp at h2; linarith
  have hFim_lo : ∀ ζ : ℂ, ζ.re < X0 → ζ.im + c / 2 ≤ (F ζ).im := fun ζ hζ => by
    have h := (Complex.abs_im_le_norm (F ζ - (ζ + c * I))).trans (hFt ζ hζ)
    have h2 := (abs_le.1 h).1
    simp at h2; linarith
  have hFim_hi : ∀ ζ : ℂ, ζ.re < X0 → (F ζ).im ≤ ζ.im + 3 * c / 2 := fun ζ hζ => by
    have h := (Complex.abs_im_le_norm (F ζ - (ζ + c * I))).trans (hFt ζ hζ)
    have h2 := (abs_le.1 h).2
    simp at h2; linarith
  -- the cutting level `Y*`
  obtain ⟨t1, ht1, hmax⟩ := (isCompact_Icc (a := ta) (b := ta + 1)).exists_isMaxOn
    (nonempty_Icc.2 (by linarith)) (Complex.continuous_im.comp_continuousOn
      (hP.mono Icc_subset_Ici_self))
  set Y : ℝ := (P t1).im with hY
  have hYle : ∀ t, ta ≤ t → t ≤ ta + 1 → (P t).im ≤ Y := fun t h1 h2 => hmax ⟨h1, h2⟩
  have hYta : (P ta).im ≤ Y := hYle ta le_rfl (by linarith)
  -- horizontal extent of `Γ` below the level `Y + 7 + 2c`
  set Ytop : ℝ := Y + 7 + 2 * c with hYtop
  have hK : IsCompact (P '' {t : ℝ | ta ≤ t ∧ (P t).im ≤ Ytop}) :=
    (isCompact_times_im_le hP hIm Ytop).image_of_continuousOn (hP.mono fun t ht => ht.1)
  obtain ⟨m, hm⟩ := (hK.image Complex.continuous_re).bddBelow
  have hmP : ∀ t, ta ≤ t → (P t).im ≤ Ytop → m ≤ (P t).re := fun t h1 h2 =>
    hm ⟨P t, ⟨t, ⟨h1, h2⟩, rfl⟩, rfl⟩
  set R2 : ℝ := |m| + |X0| with hR2
  have hR2m : -R2 ≤ m := by have := neg_abs_le m; have := abs_nonneg X0; linarith
  have hR2X : -R2 ≤ X0 := by have := neg_abs_le X0; have := abs_nonneg m; linarith [le_abs_self X0]
  -- the sets
  set O : Set ℂ := leftRegion P ta Y with hO
  set core2 : Set ℂ := {ζ | ζ.re < -R2 ∧ Y < ζ.im ∧ ζ.im < Ytop} with hcore2
  set c0 : ℂ := ⟨-R2 - 2, Y + 1⟩ with hc0
  have hc0core2 : c0 ∈ core2 := by
    refine ⟨?_, ?_, ?_⟩ <;> [simp [hc0]; simp [hc0]; (simp [hc0, hYtop]; linarith)]
  have hcore2O : core2 ⊆ O := by
    rintro ζ ⟨h1, h2, h3⟩
    refine ⟨h2, ?_⟩
    rintro ⟨t, ht, rfl⟩
    have := hmP t ht h3.le
    linarith
  have hcore2conv : Convex ℝ core2 := by
    have : core2 = {ζ : ℂ | ζ.re < -R2} ∩ ({ζ | Y < ζ.im} ∩ {ζ | ζ.im < Ytop}) := by
      ext ζ; simp [hcore2]
    rw [this]
    exact (convex_halfSpace_re_lt _).inter ((convex_halfSpace_im_gt _).inter
      (convex_halfSpace_im_lt _))
  set V0 : Set ℂ := connectedComponentIn O c0 with hV0
  have hc0O : c0 ∈ O := hcore2O hc0core2
  have hV0open : IsOpen V0 := (isOpen_leftRegion hP hIm Y).connectedComponentIn
  have hV0O : V0 ⊆ O := connectedComponentIn_subset _ _
  have hcore2V0 : core2 ⊆ V0 :=
    hcore2conv.isPreconnected.subset_connectedComponentIn hc0core2 hcore2O
  have hc0V0 : c0 ∈ V0 := hcore2V0 hc0core2
  -- the ray of `c0` misses `Γ`
  have hl : ∀ u : ℝ, 0 ≤ u → c0 - (u : ℂ) ∉ P '' Ici ta := by
    rintro u hu ⟨t, ht, hteq⟩
    have him : (P t).im = Y + 1 := by rw [hteq]; simp [hc0]
    have hre : (P t).re = -R2 - 2 - u := by rw [hteq]; simp [hc0]
    have := hmP t ht (by rw [him, hYtop]; linarith)
    linarith
  -- every point of `V0` sees the path to its right
  have hRight : ∀ ζ ∈ V0, ∃ t, ta ≤ t ∧ (P t).im = ζ.im ∧ ζ.re ≤ (P t).re := fun ζ hζ =>
    exists_pathPoint_right hP hIm hYta hc0O hl hζ
  have hV0H : ∀ ζ ∈ V0, ζ.re < X0 - 2 := fun ζ hζ => by
    obtain ⟨t, ht, -, h⟩ := hRight ζ hζ
    linarith [hPH t ht]
  have hV0H' : ∀ ζ ∈ V0, ζ.re < X0 := fun ζ hζ => by linarith [hV0H ζ hζ]
  -- the window `core` goes into `core2`
  have hFcore : ∀ ζ : ℂ, ζ.re < -R2 - 1 → Y < ζ.im → ζ.im < Y + 7 → F ζ ∈ core2 := by
    intro ζ h1 h2 h3
    have hH : ζ.re < X0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · linarith [hFre ζ hH]
    · linarith [hFim_lo ζ hH]
    · linarith [hFim_hi ζ hH]
  -- `F` maps `V0` into `O`
  have hFO : ∀ ζ ∈ V0, F ζ ∈ O := by
    intro ζ hζ
    have hH := hV0H' ζ hζ
    have hζO := hV0O hζ
    have hlo := hFim_lo ζ hH
    have hζim : Y < ζ.im := hζO.1
    refine ⟨by show Y < (F ζ).im; linarith, ?_⟩
    rintro ⟨t, ht, hteq⟩
    by_cases h1 : t ≤ ta + 1
    · have := hYle t ht h1
      rw [hteq] at this
      linarith
    · push Not at h1
      have hPt : P t = F (P (t - 1)) := by
        have := hPF (t - 1) (by linarith)
        rwa [sub_add_cancel] at this
      have heq : F ζ = F (P (t - 1)) := by rw [← hPt, hteq]
      have hmem : P (t - 1) ∈ {ζ : ℂ | ζ.re < X0} := by
        have := hPH (t - 1) (by linarith)
        show (P (t - 1)).re < X0
        linarith
      have := hFinj hH hmem heq
      exact hζO.2 ⟨t - 1, show ta ≤ t - 1 by linarith, this.symm⟩
  -- invariance
  have hinv : ∀ ζ ∈ V0, F ζ ∈ V0 := by
    have hpre : IsPreconnected (F '' V0) :=
      isPreconnected_connectedComponentIn.image F (hFc.mono hV0H')
    have hcore2F : F c0 ∈ core2 := hFcore c0 (by simp [hc0]) (by simp [hc0])
      (by simp [hc0])
    have hun : IsPreconnected (F '' V0 ∪ V0) :=
      IsPreconnected.union (F c0) ⟨c0, hc0V0, rfl⟩ (hcore2V0 hcore2F) hpre
        isPreconnected_connectedComponentIn
    have hsub : F '' V0 ∪ V0 ⊆ O := by
      rintro z (⟨ζ, hζ, rfl⟩ | hz)
      · exact hFO ζ hζ
      · exact hV0O hz
    have := hun.subset_connectedComponentIn (Or.inr hc0V0) hsub
    intro ζ hζ
    exact this (Or.inl ⟨ζ, hζ, rfl⟩)
  -- orbits
  have hiter : ∀ n : ℕ, ∀ ζ ∈ V0, F^[n] ζ ∈ V0 := by
    intro n
    induction n with
    | zero => intro ζ hζ; simpa using hζ
    | succ n ih => intro ζ hζ; rw [Function.iterate_succ_apply']; exact hinv _ (ih ζ hζ)
  have hgrow : ∀ ζ ∈ V0, ∀ n : ℕ, ζ.im + n * (c / 2) ≤ (F^[n] ζ).im := by
    intro ζ hζ n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := hFim_lo _ (hV0H' _ (hiter n ζ hζ))
      push_cast
      linarith
  refine ⟨V0, hV0open, hV0H', hinv, ⟨R2 + 1, Y, ?_⟩, ?_⟩
  · intro ζ ⟨h1, h2, h3⟩
    apply hcore2V0
    refine ⟨by linarith, h2, ?_⟩
    rw [hYtop]; linarith
  · intro ζ hζ
    rw [Filter.tendsto_atBot]
    intro b
    -- a time after which `Re P ≤ b`
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (hRe.eventually_le_atBot b)
    -- a bound for `Im P` on `[ta, max ta T]`
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := ta) (b := max ta T)).image_of_continuousOn
      (Complex.continuous_im.comp_continuousOn (hP.mono Icc_subset_Ici_self))).bddAbove
    have hgrowT : Tendsto (fun n : ℕ => ζ.im + n * (c / 2)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hgrowT.eventually_gt_atTop B)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    obtain ⟨t, ht, him, hre⟩ := hRight _ (hiter n ζ hζ)
    have hBn : B < (F^[n] ζ).im := lt_of_lt_of_le (hN n hn) (hgrow ζ hζ n)
    have htT : T ≤ t := by
      by_contra hlt
      push Not at hlt
      have h3 : (P t).im ≤ B := hB ⟨t, ⟨ht, le_trans hlt.le (le_max_right _ _)⟩, rfl⟩
      linarith
    exact hre.trans (hT t htT)

/-- The same for a near-translation by `ic` with `c < 0` (apply `snail_log` to the complex
conjugate). -/
theorem snail_log_neg {X0 c : ℝ} (hc : c < 0) {F : ℂ → ℂ}
    (hFc : ContinuousOn F {ζ | ζ.re < X0}) (hFinj : InjOn F {ζ | ζ.re < X0})
    (hFt : ∀ ζ : ℂ, ζ.re < X0 → ‖F ζ - (ζ + c * I)‖ ≤ min (-c / 2) 1)
    {P : ℝ → ℂ} {ta : ℝ} (hP : ContinuousOn P (Ici ta))
    (hPH : ∀ t, ta ≤ t → (P t).re < X0 - 2)
    (hPF : ∀ t, ta ≤ t → P (t + 1) = F (P t))
    (hIm : Tendsto (fun t => (P t).im) atTop atBot)
    (hRe : Tendsto (fun t => (P t).re) atTop atBot) :
    ∃ V0 : Set ℂ, IsOpen V0 ∧ (∀ ζ ∈ V0, ζ.re < X0) ∧ (∀ ζ ∈ V0, F ζ ∈ V0) ∧
      (∃ R y0 : ℝ, {ζ : ℂ | ζ.re < -R ∧ y0 < ζ.im ∧ ζ.im < y0 + 7} ⊆ V0) ∧
      (∀ ζ ∈ V0, Tendsto (fun n : ℕ => (F^[n] ζ).re) atTop atBot) := by
  set Fh : ℂ → ℂ := fun ζ => (starRingEnd ℂ) (F ((starRingEnd ℂ) ζ)) with hFh
  have hmapsto : MapsTo (starRingEnd ℂ) {ζ : ℂ | ζ.re < X0} {ζ | ζ.re < X0} := fun ζ hζ => by
    simpa using hζ
  have hcont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
  obtain ⟨Vh, hVo, hVH, hVF, ⟨R, y0, hw⟩, hVt⟩ := snail_log (X0 := X0) (c := -c) (by linarith)
    (F := Fh)
    (hcont.comp_continuousOn (hFc.comp hcont.continuousOn hmapsto))
    (fun a ha b hb hab => by
      have := hFinj (hmapsto ha) (hmapsto hb) ((starRingEnd ℂ).injective hab)
      exact (starRingEnd ℂ).injective this)
    (fun ζ hζ => by
      have h := hFt ((starRingEnd ℂ) ζ) (by simpa using hζ)
      have e : Fh ζ - (ζ + ((-c : ℝ) : ℂ) * I) =
          (starRingEnd ℂ) (F ((starRingEnd ℂ) ζ) - ((starRingEnd ℂ) ζ + c * I)) := by
        simp [hFh]
      rw [e, Complex.norm_conj]
      simpa [neg_div] using h)
    (P := fun t => (starRingEnd ℂ) (P t)) (ta := ta)
    (hcont.comp_continuousOn hP) (fun t ht => by simpa using hPH t ht)
    (fun t ht => by simp [hFh, hPF t ht])
    (by
      have := Filter.tendsto_neg_atBot_atTop.comp hIm
      simpa [Function.comp_def] using this) (by simpa using hRe)
  have hconjV : ∀ ζ, (starRingEnd ℂ) ζ ∈ Vh ↔ ζ ∈ (starRingEnd ℂ) ⁻¹' Vh := fun ζ => Iff.rfl
  refine ⟨(starRingEnd ℂ) ⁻¹' Vh, hVo.preimage hcont, fun ζ hζ => by simpa using hVH _ hζ,
    fun ζ hζ => ?_, ⟨R, -y0 - 7, fun ζ hζ => ?_⟩, fun ζ hζ => ?_⟩
  · have := hVF _ hζ
    simpa [hFh] using this
  · have : (starRingEnd ℂ) ζ ∈ {ζ : ℂ | ζ.re < -R ∧ y0 < ζ.im ∧ ζ.im < y0 + 7} := by
      refine ⟨by simpa using hζ.1, ?_, ?_⟩ <;> simp <;> linarith [hζ.2.1, hζ.2.2]
    exact hw this
  · have hit : ∀ n : ℕ, Fh^[n] ((starRingEnd ℂ) ζ) = (starRingEnd ℂ) (F^[n] ζ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; simp [hFh]
    have := hVt _ hζ
    simpa [hit] using this

end MLC.Quadratic
