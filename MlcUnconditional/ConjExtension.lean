import MlcUnconditional.RingMaps
import MlcUnconditional.QcAt
import MlcUnconditional.Joining
import MlcUnconditional.QcGluing

/-!
# A quasiconformal conjugacy near the unit disc extends by the identity

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "Joining two conjugacies on a ring", how the joining is applied. No code of Kurik, no result of Jaswal.

* `glue_circle`: two quasiconformal maps of the plane that fix `0` and agree on a circle can be glued along it, with the same constant.
* `exists_conj_step`, `exists_conj_limit`: a map `B` on a ring `1 < |ζ| ≤ exp b` that commutes with the square and agrees for `exp a ≤ |ζ|` with a `Q`-quasiconformal map `h₀` of the plane that fixes `0`, agrees on the whole ring with a `Q`-quasiconformal map of the plane.
* `exists_square_lift`: the lift in the logarithmic coordinate commutes with the doubling and is the identity over the unit circle.
* **`exists_conj_extension`**: the map that is the identity on the unit disc, `B` on the ring and `h₀` outside is `Q`-quasiconformal, with a normalized lift.
-/

open Set Filter Topology MeasureTheory Complex NoWanderingDomains
open scoped Real

namespace MLC.Qc

open MLC.Quadratic

noncomputable section

/-- **Gluing along a circle.** -/
theorem glue_circle {f g : ℂ → ℂ} {Q r : ℝ} (hf : IsQCGeometric f Q) (hg : IsQCGeometric g Q) (f0 : f 0 = 0) (g0 : g 0 = 0) (hr : 0 < r) (he : ∀ ζ : ℂ, ‖ζ‖ = r → f ζ = g ζ) :
    IsQCGeometric (fun ζ => if ‖ζ‖ ≤ r then f ζ else g ζ) Q := by
  have fh := hf.2.1.isHomeomorph
  have gh := hg.2.1.isHomeomorph
  set gi : ℂ → ℂ := ⇑(gh.homeomorph g).symm with hgi
  have e1 : ∀ z, gi (g z) = z := fun z => (gh.homeomorph g).symm_apply_apply z
  have e2 : ∀ z, g (gi z) = z := fun z => (gh.homeomorph g).apply_symm_apply z
  have gih : IsHomeomorph gi := (gh.homeomorph g).symm.isHomeomorph
  -- the transition keeps the circle and the disc
  have hΨ : IsHomeomorph (gi ∘ f) := gih.comp fh
  have hin : ∀ z, ‖(gi ∘ f) z‖ < r ↔ ‖z‖ < r := keeps_disc hΨ (by rw [Function.comp_apply, f0]; exact (congrArg gi g0.symm).trans (e1 0)) hr fun z => by
    constructor
    · intro h
      have h1 := he _ h
      rw [show g ((gi ∘ f) z) = f z from e2 _] at h1
      rw [← fh.injective h1]; exact h
    · intro h
      rw [Function.comp_apply, he z h, e1]; exact h
  classical
  set h : ℂ → ℂ := fun ζ => if ‖ζ‖ ≤ r then f ζ else g ζ with hh
  have hl : ∀ ζ : ℂ, ‖ζ‖ ≤ r → h ζ = f ζ := fun ζ hζ => ite_eq_left hζ
  have hu : ∀ ζ : ℂ, r ≤ ‖ζ‖ → h ζ = g ζ := fun ζ hζ => by
    rcases hζ.eq_or_lt with e | e
    · rw [hl ζ e.ge, he ζ e.symm]
    · exact ite_eq_right (not_le.2 e)
  have hc : Continuous h := Continuous.if_le fh.continuous gh.continuous continuous_norm continuous_const fun ζ hζ => he ζ hζ
  have cross : ∀ a b : ℂ, ‖a‖ ≤ r → r < ‖b‖ → f a ≠ g b := fun a b ha hb e => by
    have h1 : (gi ∘ f) a = b := by rw [Function.comp_apply, e, e1]
    rcases ha.eq_or_lt with ha | ha
    · rw [he a ha] at e; rw [gh.injective e] at ha; linarith
    · have := (hin a).2 ha; rw [h1] at this; linarith
  have hi : Function.Injective h := fun a b e => by
    rcases le_or_gt ‖a‖ r with ha | ha <;> rcases le_or_gt ‖b‖ r with hb | hb
    · rw [hl a ha, hl b hb] at e; exact fh.injective e
    · rw [hl a ha, hu b hb.le] at e; exact absurd e (cross a b ha hb)
    · rw [hu a ha.le, hl b hb] at e; exact absurd e.symm (cross b a hb ha)
    · rw [hu a ha.le, hu b hb.le] at e; exact gh.injective e
  have hhom : IsHomeomorph h := isHomeomorph_of_proper hc hi fun R => by
    obtain ⟨C, hC⟩ := proper_of_isHomeomorph gh R
    refine ⟨max C r, fun z hz => ?_⟩
    rcases le_or_gt ‖z‖ r with h' | h'
    · exact h'.trans (le_max_right _ _)
    · exact (hC z (by rwa [hu z h'.le] at hz)).trans (le_max_left _ _)
  exact isQCGeometric_glue hf hg hhom (W := {ζ | ‖ζ‖ < r}) (isOpen_lt continuous_norm continuous_const) (fun ζ hζ => hl ζ (le_of_lt hζ)) fun ζ hζ => hu ζ (not_lt.1 hζ)

lemma isPreconnected_annulus {a b : ℝ} : IsPreconnected {ζ : ℂ | Real.exp a ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp b} := by
  have e : {ζ : ℂ | Real.exp a ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp b} = ex '' {v : ℂ | a ≤ v.im ∧ v.im ≤ b} := by
    ext ζ; constructor
    · rintro ⟨h1, h2⟩
      have h0 : ζ ≠ 0 := norm_pos_iff.1 ((Real.exp_pos a).trans_le h1)
      obtain ⟨v, rfl⟩ : ∃ v, ex v = ζ := ⟨_, ex_surj h0⟩
      rw [norm_ex] at h1 h2
      exact ⟨v, ⟨Real.exp_le_exp.1 h1, Real.exp_le_exp.1 h2⟩, rfl⟩
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
      rw [mem_setOf_eq, norm_ex]; exact ⟨Real.exp_le_exp.2 h1, Real.exp_le_exp.2 h2⟩
  rw [e]
  exact ((convex_halfSpace_im_ge a).inter (convex_halfSpace_im_le b)).isPreconnected.image _ continuous_ex.continuousOn

/-- **One step**: lift, and glue the lift inside. -/
theorem exists_conj_step {B H : ℂ → ℂ} {Q a b : ℝ} (ha : 0 < a) (hab : 2 * a ≤ b) (hB : ContinuousOn B {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp b}) (hBm : ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ ≤ Real.exp b → 1 < ‖B ζ‖) (hB2 : ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ ^ 2 ≤ Real.exp b → B (ζ ^ 2) = B ζ ^ 2)
    (hH : IsQCGeometric H Q) (H0 : H 0 = 0) (heq : ∀ ζ : ℂ, Real.exp a ≤ ‖ζ‖ → ‖ζ‖ ≤ Real.exp b → H ζ = B ζ) :
    ∃ H' : ℂ → ℂ, IsQCGeometric H' Q ∧ H' 0 = 0 ∧ (∀ ζ : ℂ, Real.exp (a / 2) ≤ ‖ζ‖ → ‖ζ‖ ≤ Real.exp b → H' ζ = B ζ) ∧ ∀ ζ : ℂ, Real.exp (b / 2) ≤ ‖ζ‖ → H' ζ = H ζ := by
  have sq : ∀ t : ℝ, Real.exp (t / 2) ^ 2 = Real.exp t := fun t => by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨L, l1, l2, l3⟩ := exists_lift (x := 0) (y := 0) hH H0
  have L2 : ∀ ζ, L ζ ^ 2 = H (ζ ^ 2) := fun ζ => by have := l3 ζ; rwa [fc_eq, fc_eq, add_zero, add_zero] at this
  have Lh := l1.2.1.isHomeomorph
  -- the ring where the lift is `B` up to the sign
  set A : Set ℂ := {ζ : ℂ | Real.exp (a / 2) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp (b / 2)} with hA
  have A1 : ∀ ζ ∈ A, 1 < ‖ζ‖ := fun ζ hζ => (Real.one_lt_exp_iff.2 (by positivity)).trans_le hζ.1
  have Ab : ∀ ζ ∈ A, ‖ζ‖ ≤ Real.exp b := fun ζ hζ => hζ.2.trans (Real.exp_le_exp.2 (by linarith))
  have hsq : ∀ ζ ∈ A, L ζ ^ 2 = B ζ ^ 2 := fun ζ hζ => by
    have h1 : ‖ζ‖ ^ 2 ≤ Real.exp b := by rw [← sq b]; exact pow_le_pow_left₀ (norm_nonneg _) hζ.2 2
    rw [L2, heq _ (by rw [norm_pow, ← sq a]; exact pow_le_pow_left₀ (Real.exp_pos _).le hζ.1 2) (by rw [norm_pow]; exact h1), hB2 ζ (A1 ζ hζ) h1]
  have hB0 : ∀ ζ ∈ A, B ζ ≠ 0 := fun ζ hζ => norm_pos_iff.1 (one_pos.trans (hBm ζ (A1 ζ hζ) (Ab ζ hζ)))
  obtain ⟨M, m1, m2, m3⟩ : ∃ M : ℂ → ℂ, IsQCGeometric M Q ∧ M 0 = 0 ∧ ∀ ζ ∈ A, M ζ = B ζ := by
    rcases isPreconnected_annulus.eq_or_eq_neg_of_sq_eq Lh.continuous.continuousOn (hB.mono fun ζ hζ => ⟨A1 ζ hζ, Ab ζ hζ⟩) hsq (fun {ζ} hζ => hB0 ζ hζ) with e | e
    · exact ⟨L, l1, l2, fun ζ hζ => e hζ⟩
    · have h1 := isQCGeometric_affine_affine l1 one_ne_zero (neg_ne_zero.2 one_ne_zero) 0 0
      refine ⟨_, h1, by simp [l2], fun ζ hζ => ?_⟩
      have h2 := e hζ
      rw [Pi.neg_apply] at h2
      simp [h2]
  -- glue along the circle of radius `exp (b / 2)`
  have hrA : ∀ ζ : ℂ, ‖ζ‖ = Real.exp (b / 2) → M ζ = H ζ := fun ζ hζ => by
    rw [m3 ζ ⟨by rw [hζ]; exact Real.exp_le_exp.2 (by linarith), hζ.le⟩, heq ζ (by rw [hζ]; exact Real.exp_le_exp.2 (by linarith)) (by rw [hζ]; exact Real.exp_le_exp.2 (by linarith))]
  have g1 := glue_circle m1 hH m2 H0 (Real.exp_pos (b / 2)) hrA
  have hup : ∀ ζ : ℂ, Real.exp (b / 2) ≤ ‖ζ‖ → (fun ζ => if ‖ζ‖ ≤ Real.exp (b / 2) then M ζ else H ζ) ζ = H ζ := fun ζ hζ => by
    rcases hζ.eq_or_lt with e | e
    · show (if ‖ζ‖ ≤ Real.exp (b / 2) then M ζ else H ζ) = _
      rw [ite_eq_left e.ge, hrA ζ e.symm]
    · exact ite_eq_right (not_le.2 e)
  refine ⟨_, g1, ?_, fun ζ h1 h2 => ?_, hup⟩
  · show (if ‖(0 : ℂ)‖ ≤ Real.exp (b / 2) then M 0 else H 0) = 0
    rw [m2, H0, ite_self]
  · rcases le_total ‖ζ‖ (Real.exp (b / 2)) with h | h
    · show (if ‖ζ‖ ≤ Real.exp (b / 2) then M ζ else H ζ) = _
      rw [ite_eq_left h]; exact m3 ζ ⟨h1, h⟩
    · exact (hup ζ h).trans (heq ζ ((Real.exp_le_exp.2 (by linarith)).trans h) h2)

/-- **The limit of the steps.** -/
theorem exists_conj_limit {B h₀ : ℂ → ℂ} {Q a b : ℝ} (ha : 0 < a) (hab : 2 * a ≤ b) (hB : ContinuousOn B {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp b}) (hBm : ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ ≤ Real.exp b → 1 < ‖B ζ‖) (hB2 : ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ ^ 2 ≤ Real.exp b → B (ζ ^ 2) = B ζ ^ 2)
    (hh : IsQCGeometric h₀ Q) (h0 : h₀ 0 = 0) (heq : ∀ ζ : ℂ, Real.exp a ≤ ‖ζ‖ → ‖ζ‖ ≤ Real.exp b → h₀ ζ = B ζ) :
    ∃ g : ℂ → ℂ, IsQCGeometric g Q ∧ g 0 = 0 ∧ (∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ ≤ Real.exp b → g ζ = B ζ) ∧ ∀ ζ : ℂ, Real.exp (b / 2) ≤ ‖ζ‖ → g ζ = h₀ ζ := by
  have key : ∀ n : ℕ, ∃ H : ℂ → ℂ, IsQCGeometric H Q ∧ H 0 = 0 ∧ (∀ ζ : ℂ, Real.exp (a / 2 ^ n) ≤ ‖ζ‖ → ‖ζ‖ ≤ Real.exp b → H ζ = B ζ) ∧ ∀ ζ : ℂ, Real.exp (b / 2) ≤ ‖ζ‖ → H ζ = h₀ ζ := fun n => by
    induction n with
    | zero => exact ⟨h₀, hh, h0, fun ζ h1 h2 => heq ζ (by simpa using h1) h2, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨H, a1, a2, a3, a4⟩ := ih
      have h1 : a / 2 ^ n ≤ a := div_le_self ha.le (one_le_pow₀ one_le_two)
      obtain ⟨H', b1, b2, b3, b4⟩ := exists_conj_step (by positivity) (by linarith) hB hBm hB2 a1 a2 a3
      exact ⟨H', b1, b2, fun ζ h1 h2 => b3 ζ (by rwa [div_div, ← pow_succ]) h2, fun ζ hζ => (b4 ζ hζ).trans (a4 ζ hζ)⟩
  choose H a1 a2 a3 a4 using key
  set q : ℂ := ((Real.exp b : ℝ) : ℂ) with hq
  have nq : ‖q‖ = Real.exp b := by rw [hq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos b)]
  have hq0 : (0 : ℂ) ≠ q := by rw [ne_comm, ← norm_pos_iff, nq]; exact Real.exp_pos b
  have hHq : ∀ n, H n q = h₀ q := fun n => a4 n q (by rw [nq]; exact Real.exp_le_exp.2 (by linarith))
  have hBq : (0 : ℂ) ≠ h₀ q := fun e => hq0 (hh.2.1.isHomeomorph.injective (h0.trans e))
  obtain ⟨φ, g, hφ, hg, hlim⟩ := exists_subseq_tendstoLocallyUniformly_isQCGeometric a1 hq0 hBq a2 hHq
  have hpt : ∀ z, Tendsto (fun n => H (φ n) z) atTop (𝓝 (g z)) := fun z => (tendstoLocallyUniformlyOn_univ.2 hlim).tendsto_at (mem_univ z)
  refine ⟨g, hg, tendsto_nhds_unique (hpt 0) (tendsto_const_nhds.congr fun n => (a2 _).symm), fun ζ h1 h2 => ?_, fun ζ hζ => tendsto_nhds_unique (hpt ζ) (tendsto_const_nhds.congr fun n => (a4 _ ζ hζ).symm)⟩
  refine tendsto_nhds_unique (hpt ζ) (tendsto_const_nhds.congr' ?_)
  have hlog : 0 < Real.log ‖ζ‖ := Real.log_pos h1
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < Real.log ‖ζ‖ / a by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (a3 (φ n) ζ ?_ h2).symm
  rw [← Real.le_log_iff_exp_le (by linarith)]
  have h3 : (1 / 2 : ℝ) ^ φ n ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) (hn.trans (hφ.id_le n))
  have h4 : a / 2 ^ φ n = a * (1 / 2) ^ φ n := by rw [one_div, inv_pow]; rfl
  rw [lt_div_iff₀ ha] at hN
  rw [h4]; nlinarith

/-- **The lift** commutes with the doubling, and it is the identity over the unit circle. -/
theorem exists_square_lift {g : ℂ → ℂ} {Q b : ℝ} (hb0 : 0 < b) (hg : IsQCGeometric g Q) (g0 : g 0 = 0) (hg2 : ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ ^ 2 ≤ Real.exp b → g (ζ ^ 2) = g ζ ^ 2) :
    ∃ F : ℂ → ℂ, IsQCGeometric F Q ∧ (∀ v, ex (F v) = g (ex v)) ∧ (∀ v, F (v + 2 * π) = F v + 2 * π) ∧ (∀ v : ℂ, 0 ≤ v.im → 2 * v.im ≤ b → F (2 * v) = 2 * F v) ∧ ∀ v : ℂ, v.im = 0 → F v = v := by
  have hQ := hg.1
  obtain ⟨β₀, hb, hgb⟩ := isQCAnalytic_of_isQCGeometric hQ hg
  have k0 : 0 ≤ (Q - 1) / (Q + 1) := div_nonneg (by linarith) (by linarith)
  have k1 : (Q - 1) / (Q + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨F₀, β, c1, c2, c3, c4⟩ := exists_ex_lift hgb g0 k0 k1 hb
  have hQQ : (1 + (Q - 1) / (Q + 1)) / (1 - (Q - 1) / (Q + 1)) = Q := by field_simp; ring
  have g1 := geometric_of_normInf k0 k1 c1 c2
  rw [hQQ] at g1
  have Fc := c1.1.1.continuous
  have hconv : IsPreconnected {v : ℂ | 0 < v.im ∧ 2 * v.im ≤ b} := by
    have h1 : {v : ℂ | 0 < v.im ∧ 2 * v.im ≤ b} = {v : ℂ | 0 < v.im} ∩ {v : ℂ | v.im ≤ b / 2} := by
      ext v; simp only [mem_setOf_eq, mem_inter_iff]
      constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linarith⟩
    rw [h1]; exact ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_le (b / 2))).isPreconnected
  -- up to a period the lift commutes with the doubling
  obtain ⟨n, hn⟩ := lifts_differ (F := fun v => F₀ (2 * v)) (G := fun v => 2 * F₀ v) (by fun_prop) (by fun_prop) (S := {v : ℂ | 0 < v.im ∧ 2 * v.im ≤ b}) hconv fun v hv => by
    show ex (F₀ (2 * v)) = ex (2 * F₀ v)
    rw [c3, ex_two_mul, ex_two_mul, c3, hg2]
    · rw [norm_ex]; exact Real.one_lt_exp_iff.2 hv.1
    · rw [norm_ex, ← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; exact hv.2)
  set F : ℂ → ℂ := fun v => F₀ v + n * (2 * π) with hF
  have F2 : ∀ v : ℂ, 0 < v.im → 2 * v.im ≤ b → F (2 * v) = 2 * F v := fun v hv hv' => by
    have h1 : F₀ (2 * v) = 2 * F₀ v + n * (2 * π) := hn v ⟨hv, hv'⟩
    simp only [hF]; rw [h1]; ring
  have FC : Continuous F := by fun_prop
  have F2' : ∀ v : ℂ, 0 ≤ v.im → 2 * v.im ≤ b → F (2 * v) = 2 * F v := fun v hv hv' => by
    rcases hv.eq_or_lt with h | h
    swap
    · exact F2 v h hv'
    -- from above
    have h1 : Tendsto (fun t : ℝ => F (2 * (v + t * I)) - 2 * F (v + t * I)) (𝓝[>] 0) (𝓝 (F (2 * (v + (0 : ℝ) * I)) - 2 * F (v + (0 : ℝ) * I))) :=
      ((by fun_prop : Continuous fun t : ℝ => F (2 * (v + t * I)) - 2 * F (v + t * I)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : (fun t : ℝ => F (2 * (v + t * I)) - 2 * F (v + t * I)) =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < b / 2 by positivity)] with t ht
      have h3 : (v + t * I).im = t := by simp [← h]
      rw [F2 _ (by rw [h3]; exact ht.1) (by rw [h3]; linarith [ht.2]), sub_self]
    have h4 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h4
    exact sub_eq_zero.1 h4
  have Fp : ∀ v, F (v + 2 * π) = F v + 2 * π := fun v => by simp only [hF]; rw [c4]; ring
  have g2 := isQCGeometric_affine_affine g1 one_ne_zero one_ne_zero 0 (n * (2 * π))
  have e : (fun z => 1 * F₀ (1 * z + 0) + (n : ℂ) * (2 * π)) = F := funext fun z => by simp only [hF]; rw [one_mul, one_mul, add_zero]
  rw [e] at g2
  refine ⟨F, g2, fun v => by simp only [hF]; rw [ex_add_int, c3], Fp, F2', fun v hv => ?_⟩
  -- the difference is bounded and doubles
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn (f := fun x : ℝ => F x - x) (by fun_prop)
  have hbd : ∀ x : ℝ, ‖F x - x‖ ≤ C := fun x => by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, x - m * (2 * π) ∈ Icc (0 : ℝ) (2 * π) := by
      refine ⟨⌊x / (2 * π)⌋, ?_, ?_⟩
      · have := Int.floor_le (x / (2 * π))
        rw [le_div_iff₀ Real.two_pi_pos] at this; linarith
      · have := (Int.lt_floor_add_one (x / (2 * π))).le
        rw [div_le_iff₀ Real.two_pi_pos] at this; linarith
    have h1 := hC _ hm
    have h2 := add_int_two_pi Fp m ((x - m * (2 * π) : ℝ) : ℂ)
    have h3 : ((x - m * (2 * π) : ℝ) : ℂ) + m * (2 * π) = x := by push_cast; ring
    rw [h3] at h2
    rw [h2]
    have h4 : F ((x - m * (2 * π) : ℝ) : ℂ) + m * (2 * π) - x = F ((x - m * (2 * π) : ℝ) : ℂ) - ((x - m * (2 * π) : ℝ) : ℂ) := by linear_combination h3
    rw [h4]; exact h1
  have hv' : v = (v.re : ℂ) := Complex.ext rfl (by simpa using hv)
  have hpow : ∀ n : ℕ, ∀ x : ℝ, F ((2 ^ n * x : ℝ) : ℂ) = 2 ^ n * F x := fun n x => by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
    | succ n ih =>
      have h1 := F2' ((2 ^ n * x : ℝ) : ℂ) (by rw [Complex.ofReal_im]) (by rw [Complex.ofReal_im, mul_zero]; exact hb0.le)
      have h2 : ((2 ^ (n + 1) * x : ℝ) : ℂ) = 2 * ((2 ^ n * x : ℝ) : ℂ) := by push_cast; ring
      rw [h2, h1, ih]; ring
  rw [hv']
  by_contra hne
  have hpos : 0 < ‖F (v.re : ℂ) - v.re‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖F (v.re : ℂ) - v.re‖) one_lt_two
  have h1 := hbd (2 ^ n * v.re)
  have h2 : F ((2 ^ n * v.re : ℝ) : ℂ) - ((2 ^ n * v.re : ℝ) : ℂ) = 2 ^ n * (F (v.re : ℂ) - v.re) := by rw [hpow]; push_cast; ring
  rw [h2, norm_mul, norm_pow, Complex.norm_two] at h1
  rw [div_lt_iff₀ hpos] at hn
  linarith

lemma geometric_id {Q : ℝ} (hQ : 1 ≤ Q) : IsQCGeometric (fun z : ℂ => z) Q := by
  obtain ⟨b, h1, h2⟩ := normInf_of_diffeo (isDiffeo_mul (a := 1) one_ne_zero) le_rfl
  have e : (fun z : ℂ => 1 * z) = fun z => z := funext fun z => one_mul z
  rw [e] at h1
  exact isQCGeometric_of_isQCAnalytic hQ (h2.trans (div_nonneg (by linarith) (by linarith))) h1

/-- **The extension by the identity.** -/
theorem exists_conj_extension {B h₀ : ℂ → ℂ} {Q a b : ℝ} (ha : 0 < a) (hab : 2 * a ≤ b) (hB : ContinuousOn B {ζ | 1 < ‖ζ‖ ∧ ‖ζ‖ ≤ Real.exp b}) (hBm : ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ ≤ Real.exp b → 1 < ‖B ζ‖) (hB2 : ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ ^ 2 ≤ Real.exp b → B (ζ ^ 2) = B ζ ^ 2)
    (hh : IsQCGeometric h₀ Q) (h0 : h₀ 0 = 0) (heq : ∀ ζ : ℂ, Real.exp a ≤ ‖ζ‖ → ‖ζ‖ ≤ Real.exp b → h₀ ζ = B ζ) :
    ∃ g : ℂ → ℂ, IsQCGeometric g Q ∧ (∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ ≤ Real.exp b → g ζ = B ζ) ∧ (∀ ζ : ℂ, Real.exp (b / 2) ≤ ‖ζ‖ → g ζ = h₀ ζ) ∧ ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → g ζ = ζ := by
  have hb : 0 < b := by linarith
  obtain ⟨g, g1, g0, gB, gh⟩ := exists_conj_limit ha hab hB hBm hB2 hh h0 heq
  have le2 : ∀ {ζ : ℂ}, 1 < ‖ζ‖ → ‖ζ‖ ^ 2 ≤ Real.exp b → ‖ζ‖ ≤ Real.exp b := fun {ζ} h1 h2 => by nlinarith
  obtain ⟨F, -, F1, -, -, F2⟩ := exists_square_lift hb g1 g0 fun ζ hζ hζ' => by
    rw [gB ζ hζ (le2 hζ hζ'), gB _ (by rw [norm_pow]; exact one_lt_pow₀ hζ two_ne_zero) (by rw [norm_pow]; exact hζ'), hB2 ζ hζ hζ']
  have circ : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ = g ζ := fun ζ hζ => by
    have h1 : ζ ≠ 0 := norm_pos_iff.1 (by rw [hζ]; exact one_pos)
    obtain ⟨v, rfl⟩ : ∃ v, ex v = ζ := ⟨_, ex_surj h1⟩
    rw [norm_ex, Real.exp_eq_one_iff] at hζ
    rw [← F1, F2 v hζ]
  have key := glue_circle (geometric_id g1.1) g1 rfl g0 one_pos circ
  have hup : ∀ ζ : ℂ, 1 < ‖ζ‖ → (fun ζ => if ‖ζ‖ ≤ 1 then (fun z : ℂ => z) ζ else g ζ) ζ = g ζ := fun ζ hζ => ite_eq_right (not_le.2 hζ)
  exact ⟨_, key, fun ζ h1 h2 => (hup ζ h1).trans (gB ζ h1 h2), fun ζ hζ => (hup ζ ((Real.one_lt_exp_iff.2 (by positivity)).trans_le hζ)).trans (gh ζ hζ), fun ζ hζ => ite_eq_left hζ⟩

end

end MLC.Qc
