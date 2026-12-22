import Mlc.Foundations.FWindArcs
/-!
# Separation by loops: rays, unbounded sets, and Jordan curves with a straight segment

* `windingNumber_eq_zero_of_not_isBounded`: the winding number vanishes on every unbounded
  preconnected set disjoint from the loop (in particular on the unbounded component of the
  complement);
* `exists_mem_ray_of_windingNumber_ne_zero`: a loop with nonzero winding around `z` meets every
  ray from `z` (an essential loop of a round annulus meets every radius);
* `windingNumber_affine`: invariance under complex affine maps `w ↦ m + h w`;
* `windingNumber_jump_segment`: if a loop is a straight segment `[a, b]` followed by a path `A`
  from `b` back to `a` avoiding the midpoint of `[a, b]`, the winding numbers at two points close to
  the midpoint, on the two sides of the segment, differ by one;
* `jordan_segment_not_isPreconnected` (**the easier half of the Jordan curve theorem** for Jordan
  curves containing a straight segment, e.g. polygons): the complement of such a Jordan curve is
  not connected, and some point of it has winding number `≠ 0`.

General Jordan curves are treated in `FWindJordanCurve` (`jordan_curve_not_isPreconnected`); the
version here also gives a point of nonzero winding number.
-/

open Complex Set Topology Metric
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

/-! ## Unbounded sets and rays -/

/-- The winding number vanishes on every unbounded preconnected set disjoint from the loop. -/
theorem windingNumber_eq_zero_of_not_isBounded (γ : C(𝕀, ℂ)) (hloop : γ 0 = γ 1) {S : Set ℂ}
    (hS : IsPreconnected S) (hSb : ¬ Bornology.IsBounded S) (hSγ : ∀ z ∈ S, ∀ t, γ t ≠ z)
    {z : ℂ} (hz : z ∈ S) : windingNumber γ z = 0 := by
  obtain ⟨t₀, -, ht₀⟩ := (isCompact_univ (X := 𝕀)).exists_isMaxOn univ_nonempty
    (f := fun t => ‖γ t‖) (by fun_prop)
  have : ∃ w ∈ S, ‖γ t₀‖ < ‖w‖ := by
    by_contra h
    push Not at h
    exact hSb (isBounded_iff_forall_norm_le.mpr ⟨_, h⟩)
  obtain ⟨w, hw, hlt⟩ := this
  rw [windingNumber_eq_of_isPreconnected γ hloop hS hSγ hz hw]
  refine windingNumber_eq_zero_of_norm_lt γ hloop (w := 0) (fun t => ?_)
  rw [sub_zero, zero_sub, norm_neg]
  exact (ht₀ (mem_univ t)).trans_lt hlt

/-- A loop with nonzero winding number around `z` meets every ray `{z + r e^{iθ} : r > 0}`. -/
theorem exists_mem_ray_of_windingNumber_ne_zero (γ : C(𝕀, ℂ)) (hloop : γ 0 = γ 1) {z : ℂ}
    (hz : ∀ t, γ t ≠ z) (hw : windingNumber γ z ≠ 0) (θ : ℝ) :
    ∃ t, ∃ r : ℝ, 0 < r ∧ γ t = z + r * ePt θ := by
  by_contra hno
  push Not at hno
  let ray : ℝ → ℂ := fun r => z + r * ePt θ
  have hray : Continuous ray := by fun_prop
  have hS : IsPreconnected (ray '' Ici 0) := isPreconnected_Ici.image _ hray.continuousOn
  have hSb : ¬ Bornology.IsBounded (ray '' Ici 0) := by
    intro hb
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
    have h1 := hC (ray (‖z‖ + |C| + 1)) ⟨_, by simp only [mem_Ici]; positivity, rfl⟩
    have h2 : ‖ray (‖z‖ + |C| + 1)‖ ≥ (‖z‖ + |C| + 1) - ‖z‖ := by
      have := norm_sub_norm_le (ray (‖z‖ + |C| + 1)) (-z)
      simp only [ray, sub_neg_eq_add, norm_neg] at this
      have h3 : ‖z + ((‖z‖ + |C| + 1 : ℝ) : ℂ) * ePt θ + -z‖ = ‖z‖ + |C| + 1 := by
        rw [add_neg_cancel_comm, norm_mul, norm_ePt, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
      simp only [ray]
      have h4 := norm_sub_norm_le (z + ((‖z‖ + |C| + 1 : ℝ) : ℂ) * ePt θ + -z) (-z)
      rw [h3, norm_neg] at h4
      have h5 : z + ((‖z‖ + |C| + 1 : ℝ) : ℂ) * ePt θ + -z - -z =
          z + ((‖z‖ + |C| + 1 : ℝ) : ℂ) * ePt θ := by ring
      rw [h5] at h4
      linarith
    linarith [le_abs_self C]
  have hSγ : ∀ w ∈ ray '' Ici 0, ∀ t, γ t ≠ w := by
    rintro _ ⟨r, hr, rfl⟩ t
    rcases (mem_Ici.mp hr).eq_or_lt with h | h
    · subst h; simpa [ray] using hz t
    · exact hno t r h
  exact hw (windingNumber_eq_zero_of_not_isBounded γ hloop hS hSb hSγ ⟨0, self_mem_Ici, by simp [ray]⟩)

/-! ## Affine invariance -/

/-- Winding numbers are invariant under the affine maps `w ↦ m + h w`, `h ≠ 0`. -/
theorem windingNumber_affine (γ : C(𝕀, ℂ)) (z m : ℂ) {h : ℂ} (hh : h ≠ 0) (γ' : C(𝕀, ℂ))
    (hγ' : ∀ t, γ' t = m + h * γ t) : windingNumber γ' (m + h * z) = windingNumber γ z := by
  by_cases hz : ∀ t, γ t ≠ z
  · obtain ⟨L, hL⟩ := exists_lift γ hz
    apply windingNumber_eq_of_logChange_eq
    rw [logChange_eq_of_lift γ z L.continuous hL, logChange_eq_of_lift γ' _
      (L := fun t => log h + L t) (by fun_prop) (fun t => by
        rw [exp_add, exp_log hh, hL, hγ']; ring)]
    ring
  · push Not at hz
    obtain ⟨t, ht⟩ := hz
    simp only [windingNumber, logChange]
    rw [dite_eq_right (fun H => H t (by rw [hγ', ht])), dite_eq_right (fun H => H t ht)]

/-! ## The normalized segment `[-1, 1]` -/

/-- The segment from `-1` to `1`. -/
def segUnit : Path (-1 : ℂ) 1 where
  toFun t := ((2 * (t : ℝ) - 1 : ℝ) : ℂ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by norm_num

/-- The arc `t ↦ e^{i(θ₁ + t(θ₂ - θ₁))}` of the unit circle. -/
def uarc (θ₁ θ₂ : ℝ) : Path (ePt θ₁) (ePt θ₂) where
  toFun u := ePt (θ₁ + u * (θ₂ - θ₁))
  continuous_toFun := by unfold ePt; fun_prop
  source' := by simp
  target' := by simp

theorem logChange_uarc (θ₁ θ₂ : ℝ) :
    logChange (uarc θ₁ θ₂).toContinuousMap 0 = (θ₂ - θ₁ : ℝ) * I := by
  rw [logChange_eq_of_lift _ 0 (L := fun u => ((θ₁ + u * (θ₂ - θ₁) : ℝ) : ℂ) * I)
    (by fun_prop) (fun u => by rw [sub_zero]; rfl)]
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
  push_cast; ring

theorem ePt_pi : ePt π = -1 := by simp [ePt, exp_pi_mul_I]
theorem ePt_neg_pi : ePt (-π) = -1 := by
  have : ePt (-π) = ePt (-π + 2 * π) := (ePt_add_two_pi _).symm
  rw [this, show -π + 2 * π = π by ring, ePt_pi]
theorem ePt_zero : ePt 0 = 1 := by simp [ePt]

/-- The upper unit semicircle from `-1` to `1` (through `i`). -/
def semiUp : Path (-1 : ℂ) 1 := (uarc π 0).cast ePt_pi.symm ePt_zero.symm

/-- The lower unit semicircle from `-1` to `1` (through `-i`). -/
def semiDown : Path (-1 : ℂ) 1 := (uarc (-π) 0).cast ePt_neg_pi.symm ePt_zero.symm

theorem im_ePt (θ : ℝ) : (ePt θ).im = Real.sin θ := exp_ofReal_mul_I_im θ

theorem semiUp_im (t : 𝕀) : 0 ≤ (semiUp t).im := by
  change 0 ≤ (ePt (π + t * (0 - π))).im
  rw [im_ePt]
  apply Real.sin_nonneg_of_nonneg_of_le_pi <;> nlinarith [t.2.1, t.2.2, Real.pi_pos]

theorem semiDown_im (t : 𝕀) : (semiDown t).im ≤ 0 := by
  change (ePt (-π + t * (0 - -π))).im ≤ 0
  rw [im_ePt]
  apply Real.sin_nonpos_of_nonpos_of_neg_pi_le <;> nlinarith [t.2.1, t.2.2, Real.pi_pos]

theorem norm_semiUp (t : 𝕀) : ‖semiUp t‖ = 1 := norm_ePt _
theorem norm_semiDown (t : 𝕀) : ‖semiDown t‖ = 1 := norm_ePt _

theorem segUnit_im (t : 𝕀) : (segUnit t).im = 0 := by
  change (((2 * (t : ℝ) - 1 : ℝ) : ℂ)).im = 0
  exact ofReal_im _

theorem norm_segUnit_le (t : 𝕀) : ‖segUnit t‖ ≤ 1 := by
  change ‖(((2 * (t : ℝ) - 1 : ℝ) : ℂ))‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [t.2.1, t.2.2]

/-- If the loop `[-1, 1] · A` (`A` a path from `1` to `-1` avoiding `0`) is given, then for small
`ε > 0` the winding numbers at `εi` and `-εi` differ by one. -/
theorem windingNumber_jump_segUnit (A : Path (1 : ℂ) (-1)) (hA : ∀ t, A t ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ t, (segUnit.trans A) t ≠ ε * I) ∧ (∀ t, (segUnit.trans A) t ≠ -ε * I) ∧
      windingNumber (segUnit.trans A).toContinuousMap (ε * I) =
        windingNumber (segUnit.trans A).toContinuousMap (-ε * I) + 1 := by
  obtain ⟨t₀, -, ht₀⟩ := (isCompact_univ (X := 𝕀)).exists_isMinOn univ_nonempty
    (f := fun t => ‖A t‖) (by fun_prop)
  set δ := ‖A t₀‖ with hδdef
  have hδ : 0 < δ := norm_pos_iff.mpr (hA t₀)
  have hAδ : ∀ t, δ ≤ ‖A t‖ := fun t => ht₀ (mem_univ t)
  set ε := min (1 / 2) (δ / 2) with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hεδ : ε < δ := by have := min_le_right (1 / 2 : ℝ) (δ / 2); linarith
  set p : ℂ := ε * I with hp
  set q : ℂ := -ε * I with hq
  have hpn : ‖p‖ = ε := by simp [hp, abs_of_pos hε]
  have hqn : ‖q‖ = ε := by simp [hq, abs_of_pos hε]
  have hpim : p.im = ε := by simp [hp]
  have hqim : q.im = -ε := by simp [hq]
  -- avoidance of `p` and `q` by the pieces
  have av_seg : ∀ z : ℂ, z.im ≠ 0 → ∀ t, segUnit t ≠ z := fun z hz t h => by
    have := segUnit_im t; rw [h] at this; exact hz this
  have av_A : ∀ z : ℂ, ‖z‖ ≤ ε → ∀ t, A t ≠ z := fun z hz t h => by
    have := hAδ t; rw [h] at this; linarith
  have av_up : ∀ z : ℂ, ‖z‖ ≤ ε → ∀ t, semiUp t ≠ z := fun z hz t h => by
    have := norm_semiUp t; rw [h] at this; linarith
  have av_down : ∀ z : ℂ, ‖z‖ ≤ ε → ∀ t, semiDown t ≠ z := fun z hz t h => by
    have := norm_semiDown t; rw [h] at this; linarith
  have hp_im : p.im ≠ 0 := by rw [hpim]; exact hε.ne'
  have hq_im : q.im ≠ 0 := by rw [hqim]; linarith
  -- the loops
  let Λ : Path (-1 : ℂ) (-1) := semiDown.trans A
  let C₁ : Path (-1 : ℂ) (-1) := segUnit.trans semiDown.symm
  let C₂ : Path (-1 : ℂ) (-1) := segUnit.trans semiUp.symm
  let O : Path (-1 : ℂ) (-1) := semiUp.trans semiDown.symm
  have lc : ∀ (ℓ : Path (-1 : ℂ) (-1)) (z : ℂ), (∀ t, ℓ t ≠ z) →
      logChange ℓ.toContinuousMap z = windingNumber ℓ.toContinuousMap z * (2 * π * I) :=
    fun ℓ z hz => logChange_eq_windingNumber _ hz (by simp)
  -- `Λ` does not separate `p` from `q`
  have wΛ : windingNumber Λ.toContinuousMap p = windingNumber Λ.toContinuousMap q := by
    let s : C(𝕀, ℂ) := ⟨fun u => ((ε * (1 - 2 * (u : ℝ)) : ℝ) : ℂ) * I, by fun_prop⟩
    have hs : ∀ u, ‖s u‖ ≤ ε := fun u => by
      simp only [s, ContinuousMap.coe_mk, norm_mul, Complex.norm_real, norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos hε]
      have : |1 - 2 * (u : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith [u.2.1, u.2.2]
      nlinarith
    have := windingNumber_eq_of_path Λ.toContinuousMap (by simp) s (fun u t =>
      forall_trans (P := fun w => w ≠ s u) (av_down _ (hs u)) (av_A _ (hs u)) t)
    have hs0 : s 0 = p := by simp [s, hp]
    have hs1 : s 1 = q := by simp [s, hq]; ring
    rwa [hs0, hs1] at this
  -- the rays
  have wC₁ : windingNumber C₁.toContinuousMap p = 0 := by
    let s : C(𝕀, ℂ) := ⟨fun u => ((ε + 3 * (u : ℝ) : ℝ) : ℂ) * I, by fun_prop⟩
    have hsim : ∀ u, 0 < (s u).im := fun u => by
      simp only [s, ContinuousMap.coe_mk, mul_im, ofReal_re, I_im, ofReal_im, I_re]
      nlinarith [u.2.1]
    have h := windingNumber_eq_of_path C₁.toContinuousMap (by simp) s (fun u t =>
      forall_trans (P := fun w => w ≠ s u) (av_seg _ (hsim u).ne')
        (forall_symm (P := fun w => w ≠ s u) (fun t h => by
          have := semiDown_im t; rw [h] at this; linarith [hsim u])) t)
    have hs0 : s 0 = p := by simp [s, hp]
    rw [hs0] at h
    rw [h]
    refine windingNumber_eq_zero_of_norm_lt _ (by simp) (w := 0) (fun t => ?_)
    rw [sub_zero, zero_sub, norm_neg]
    have hs1 : ‖s 1‖ = ε + 3 := by
      simp only [s, ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one, norm_mul, norm_I,
        Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_pos (by linarith)
    rw [hs1]
    have := forall_trans (P := fun w => ‖w‖ ≤ 1) norm_segUnit_le
      (forall_symm (P := fun w => ‖w‖ ≤ 1) (fun t => (norm_semiDown t).le)) t
    change ‖(segUnit.trans semiDown.symm) t‖ < _
    linarith
  have wC₂ : windingNumber C₂.toContinuousMap q = 0 := by
    let s : C(𝕀, ℂ) := ⟨fun u => -(((ε + 3 * (u : ℝ) : ℝ) : ℂ) * I), by fun_prop⟩
    have hsim : ∀ u, (s u).im < 0 := fun u => by
      simp only [s, ContinuousMap.coe_mk, neg_im, mul_im, ofReal_re, I_im, ofReal_im, I_re]
      nlinarith [u.2.1]
    have h := windingNumber_eq_of_path C₂.toContinuousMap (by simp) s (fun u t =>
      forall_trans (P := fun w => w ≠ s u) (av_seg _ (hsim u).ne)
        (forall_symm (P := fun w => w ≠ s u) (fun t h => by
          have := semiUp_im t; rw [h] at this; linarith [hsim u])) t)
    have hs0 : s 0 = q := by simp [s, hq]
    rw [hs0] at h
    rw [h]
    refine windingNumber_eq_zero_of_norm_lt _ (by simp) (w := 0) (fun t => ?_)
    rw [sub_zero, zero_sub, norm_neg]
    have hs1 : ‖s 1‖ = ε + 3 := by
      simp only [s, ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one, norm_mul, norm_I, norm_neg,
        Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_pos (by linarith)
    rw [hs1]
    have := forall_trans (P := fun w => ‖w‖ ≤ 1) norm_segUnit_le
      (forall_symm (P := fun w => ‖w‖ ≤ 1) (fun t => (norm_semiUp t).le)) t
    change ‖(segUnit.trans semiUp.symm) t‖ < _
    linarith
  -- the circle
  have hup0 : ∀ t, semiUp t ≠ 0 := fun t h => by
    have := norm_semiUp t; rw [h, norm_zero] at this; exact zero_ne_one this
  have hdown0 : ∀ t, semiDown t ≠ 0 := fun t h => by
    have := norm_semiDown t; rw [h, norm_zero] at this; exact zero_ne_one this
  have wO : windingNumber O.toContinuousMap q = -1 := by
    rw [windingNumber_eq_of_norm_lt O.toContinuousMap (by simp) (w := 0) (fun t => by
      rw [sub_zero, sub_zero, hqn]
      have := forall_trans (P := fun w => ‖w‖ = 1) norm_semiUp
        (forall_symm (P := fun w => ‖w‖ = 1) norm_semiDown) t
      change _ < ‖(semiUp.trans semiDown.symm) t‖
      rw [this]; linarith)]
    apply windingNumber_eq_of_logChange
    rw [logChange_trans _ _ hup0 (forall_symm (P := fun w => w ≠ 0) hdown0),
      logChange_symm _ hdown0]
    have e1 : logChange semiUp.toContinuousMap 0 = (0 - π : ℝ) * I := by
      rw [← logChange_uarc π 0]; exact logChange_congr (fun t => rfl)
    have e2 : logChange semiDown.toContinuousMap 0 = (0 - -π : ℝ) * I := by
      rw [← logChange_uarc (-π) 0]; exact logChange_congr (fun t => rfl)
    rw [e1, e2]; push_cast; ring
  -- assembling
  have hpε : ‖p‖ ≤ ε := hpn.le
  have hqε : ‖q‖ ≤ ε := hqn.le
  have hΓp : ∀ t, (segUnit.trans A) t ≠ p :=
    forall_trans (P := fun w => w ≠ p) (av_seg p hp_im) (av_A p hpε)
  have hΓq : ∀ t, (segUnit.trans A) t ≠ q :=
    forall_trans (P := fun w => w ≠ q) (av_seg q hq_im) (av_A q hqε)
  refine ⟨ε, hε, hΓp, hΓq, ?_⟩
  have key : logChange (segUnit.trans A).toContinuousMap p -
      logChange (segUnit.trans A).toContinuousMap q = 2 * π * I := by
    have dΓ : ∀ z, ‖z‖ ≤ ε → z.im ≠ 0 → logChange (segUnit.trans A).toContinuousMap z =
        logChange segUnit.toContinuousMap z + logChange A.toContinuousMap z :=
      fun z hz hz' => logChange_trans _ _ (av_seg z hz') (av_A z hz)
    have dΛ : ∀ z, ‖z‖ ≤ ε → logChange Λ.toContinuousMap z =
        logChange semiDown.toContinuousMap z + logChange A.toContinuousMap z :=
      fun z hz => logChange_trans _ _ (av_down z hz) (av_A z hz)
    have dC₁ : ∀ z, ‖z‖ ≤ ε → z.im ≠ 0 → logChange C₁.toContinuousMap z =
        logChange segUnit.toContinuousMap z - logChange semiDown.toContinuousMap z :=
      fun z hz hz' => by
        rw [logChange_trans _ _ (av_seg z hz') (forall_symm (P := fun w => w ≠ z)
          (av_down z hz)), logChange_symm _ (av_down z hz)]; ring
    have dC₂ : ∀ z, ‖z‖ ≤ ε → z.im ≠ 0 → logChange C₂.toContinuousMap z =
        logChange segUnit.toContinuousMap z - logChange semiUp.toContinuousMap z :=
      fun z hz hz' => by
        rw [logChange_trans _ _ (av_seg z hz') (forall_symm (P := fun w => w ≠ z)
          (av_up z hz)), logChange_symm _ (av_up z hz)]; ring
    have dO : ∀ z, ‖z‖ ≤ ε → logChange O.toContinuousMap z =
        logChange semiUp.toContinuousMap z - logChange semiDown.toContinuousMap z :=
      fun z hz => by
        rw [logChange_trans _ _ (av_up z hz) (forall_symm (P := fun w => w ≠ z)
          (av_down z hz)), logChange_symm _ (av_down z hz)]; ring
    have hΛpq : logChange Λ.toContinuousMap p = logChange Λ.toContinuousMap q := by
      rw [lc Λ p (forall_trans (P := fun w => w ≠ p) (av_down p hpε) (av_A p hpε)),
        lc Λ q (forall_trans (P := fun w => w ≠ q) (av_down q hqε) (av_A q hqε)), wΛ]
    have hC₁p : logChange C₁.toContinuousMap p = 0 := by
      rw [lc C₁ p (forall_trans (P := fun w => w ≠ p) (av_seg p hp_im)
        (forall_symm (P := fun w => w ≠ p) (av_down p hpε))), wC₁]; simp
    have hC₂q : logChange C₂.toContinuousMap q = 0 := by
      rw [lc C₂ q (forall_trans (P := fun w => w ≠ q) (av_seg q hq_im)
        (forall_symm (P := fun w => w ≠ q) (av_up q hqε))), wC₂]; simp
    have hOq : logChange O.toContinuousMap q = -(2 * π * I) := by
      rw [lc O q (forall_trans (P := fun w => w ≠ q) (av_up q hqε)
        (forall_symm (P := fun w => w ≠ q) (av_down q hqε))), wO]; simp
    rw [dΓ p hpε hp_im, dΓ q hqε hq_im]
    rw [dΛ p hpε, dΛ q hqε] at hΛpq
    rw [dC₁ p hpε hp_im] at hC₁p
    rw [dC₂ q hqε hq_im] at hC₂q
    rw [dO q hqε] at hOq
    linear_combination hΛpq + hC₁p - hC₂q - hOq
  have hp' := lc (segUnit.trans A) p hΓp
  have hq' := lc (segUnit.trans A) q hΓq
  rw [hp', hq'] at key
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have : ((windingNumber (segUnit.trans A).toContinuousMap p : ℂ) -
      windingNumber (segUnit.trans A).toContinuousMap q - 1) * (2 * π * I) = 0 := by
    linear_combination key
  have h3 := (mul_eq_zero.mp this).resolve_right h2
  have h4 : ((windingNumber (segUnit.trans A).toContinuousMap p -
      windingNumber (segUnit.trans A).toContinuousMap q - 1 : ℤ) : ℂ) = 0 := by
    push_cast; exact h3
  have h5 : windingNumber (segUnit.trans A).toContinuousMap p -
      windingNumber (segUnit.trans A).toContinuousMap q - 1 = 0 := by exact_mod_cast h4
  linarith

end MLC.Foundations.Wind
