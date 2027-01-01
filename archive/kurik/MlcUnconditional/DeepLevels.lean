import MlcUnconditional.Primitive
import MlcUnconditional.Windows
import MlcUnconditional.Separators
import Mlc.Foundations.FKoebeDisc

/-!
# Deep levels: one univalent disc for infinitely many levels is enough

Let `K_1 ⊋ K_2 ⊋ ⋯` be a nest, and let `r_k` be the root of `K_k`.

* `diam_le_of_omit`: if `ψ` is univalent on the unit disc, a set `K` is in `ψ(|w| ≤ 1/2)`, and a point `y` is not in the image of `ψ`, then `diam K ≤ 2916 |y - z|` for every `z ∈ K`. This is Koebe's distortion theorem.
* **`shrinks_of_discs`**: suppose that for infinitely many `n` there is such a `ψ` for `K_{n+1}` whose image contains none of the roots `r_1, …, r_n`. Then the nest shrinks. No bound for the size of the image is assumed.
* **`shrinks_of_charts`**: the same with the inverse map `χ`: a univalent function on an open set `D ⊇ K_{n+1}` onto a disc `B(ω, R)`, with `|χ - ω| ≤ R/2` on `K_{n+1}`, and no root `r_k`, `k ≤ n`, in `D`.

* **`shrinks_of_energy`**: the same with functions in place of discs: for infinitely many `n` a `C¹` function `u` that is `1` on `K_{n+1}` and `0` off an open set `W` without holes and without the roots `r_1, …, r_n`, with one bound for
  the energy `∫ |∇u|²`.

How it is meant to be used. For a satellite level let `N` be the period of the levels before, `p/q` the rotation number, and `χ` the logarithm of the multiplier of the cycle of period `N` that attracts in the main component of `K_n`.
The inequality of Pommerenke, Levin and Yoccoz puts `χ(K_{n+1})` in a disc of radius `2 N log 2 / q` about `ω = 2πi p/q`. So the nest shrinks if for infinitely many levels `χ` has a univalent inverse on the disc of twice this
radius, with values in the wake of `K_n`: the roots of the levels `≤ n` are not in this wake. This is close to the "`n`-deep" rotation numbers of G. Levin (arXiv:math/0702011, Definition 5.1), who proves that they are deep if `|p|` is
larger than a constant times `4^N`. What is known and what is conjectured here on the condition for `p/q` is in `docs/plans/explicit_growth.md`.

The proof of `shrinks_of_discs`. The roots of the good levels have two that are near each other. The one of the smaller level is not in the image of `ψ` for the larger one, and the other one is in the copy.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal Real

namespace MLC.Necklace

noncomputable section

/-- **A univalent disc that omits a near point is small.** -/
theorem diam_le_of_omit {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hinj : InjOn ψ (ball 0 1)) {K : Set ℂ} (hK : K ⊆ ψ '' closedBall 0 (1 / 2)) {y z : ℂ} (hy : y ∉ ψ '' ball 0 1) (hz : z ∈ K) :
    diam K ≤ 2916 * dist y z := by
  obtain ⟨w, hw, rfl⟩ := hK hz
  have hsub : ball w (1 / 2) ⊆ ball 0 1 := ball_subset_ball' (by rw [mem_closedBall] at hw; linarith)
  -- the derivative at the point of `K`
  have h1 := (Foundations.Koebe.disc_shape (ψ := ψ) (c := w) (R := 1 / 2) (by norm_num) (hψ.mono hsub) (hinj.mono hsub) (t := 1 / 2) (by norm_num) (by norm_num)).1
  have h2 : ‖deriv ψ w‖ * (1 / 2) * (1 / 2 / (1 + 1 / 2) ^ 2) ≤ dist y (ψ w) := by
    by_contra h
    push Not at h
    obtain ⟨v, hv, e⟩ := h1 (mem_ball.2 h)
    exact hy ⟨v, hsub (ball_subset_ball (by norm_num) hv), e⟩
  -- the derivative at the center
  have h3 := Foundations.Koebe.disc_distortion_ratio (ψ := ψ) (c := 0) (R := 1) one_pos hψ hinj (t := 1 / 2) (by norm_num) (by norm_num) (z := 0) (w := w) (by simp) (by simpa using hw)
  have h4 := (Foundations.Koebe.disc_shape (ψ := ψ) (c := 0) (R := 1) one_pos hψ hinj (t := 1 / 2) (by norm_num) (by norm_num)).2
  have h5 : diam K ≤ 2 * (‖deriv ψ 0‖ * 1 * (1 / 2 / (1 - 1 / 2) ^ 2)) := by
    refine diam_le_of_subset_closedBall (by positivity) (x := ψ 0) ((hK.trans ?_).trans h4)
    rw [mul_one]
  have h6 : ((1 + 1 / 2 : ℝ) / (1 - 1 / 2)) ^ 4 = 81 := by norm_num
  rw [h6] at h3
  norm_num at h2 h5
  linarith

variable {l : ℕ → T.P}

lemma root_mem (w : List T.P) : T.root w ∈ Subtype.val '' T.copy w := ⟨_, ⟨⟨1 / 4, quarter_mem_M⟩, rfl⟩, rfl⟩

/-- **Two near roots.** If a property holds for infinitely many levels, for every `ε` there is such a level `n` and a level `k ≤ n` whose root is `ε`-near the root of the level `n + 1`. -/
lemma exists_near_root {P : ℕ → Prop} (h : ∀ N, ∃ n, N ≤ n ∧ P n) {ε : ℝ} (hε : 0 < ε) : ∃ n k, P n ∧ 1 ≤ k ∧ k ≤ n ∧ dist (T.root (T.pre l k)) (T.root (T.pre l (n + 1))) < ε := by
  choose g hg hP using h
  let s : ℕ → ℕ := fun j => Nat.rec (g 0) (fun _ m => g (m + 1)) j
  have hs : ∀ j, s (j + 1) = g (s j + 1) := fun _ => rfl
  have hmono : StrictMono s := strictMono_nat_of_lt_succ fun j => by rw [hs]; exact (Nat.lt_succ_self _).trans_le (hg _)
  have hgood : ∀ j, P (s j) := fun j => by cases j with
    | zero => exact hP 0
    | succ j => exact hP _
  have hrM : ∀ j, T.root (T.pre l (s j + 1)) ∈ M := fun j => by obtain ⟨x, -, e⟩ := root_mem (T.pre l (s j + 1)); rw [← e]; exact x.2
  obtain ⟨a, -, φ, hφ, hlim⟩ := isCompact_M.tendsto_subseq hrM
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hlim _ (half_pos hε)
  have e1 := hJ J le_rfl; have e2 := hJ (J + 1) (Nat.le_succ J)
  simp only [Function.comp_apply] at e1 e2
  have h1 := dist_triangle_right (T.root (T.pre l (s (φ J) + 1))) (T.root (T.pre l (s (φ (J + 1)) + 1))) a
  exact ⟨s (φ (J + 1)), s (φ J) + 1, hgood _, Nat.le_add_left _ _, hmono (hφ (Nat.lt_succ_self J)), by linarith⟩

lemma diam_val (w : List T.P) : diam (Subtype.val '' T.copy w) = diam (T.copy w) := isometry_subtype_coe.diam_image _

/-- **One univalent disc for infinitely many levels is enough**, if it does not contain the roots of the levels before. -/
theorem shrinks_of_discs (h : ∀ N, ∃ n, N ≤ n ∧ ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ InjOn ψ (ball 0 1) ∧ Subtype.val '' T.copy (T.pre l (n + 1)) ⊆ ψ '' closedBall 0 (1 / 2) ∧
    ∀ k, 1 ≤ k → k ≤ n → T.root (T.pre l k) ∉ ψ '' ball 0 1) : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  refine shrinks_of_forall fun j => ?_
  have hε : (0 : ℝ) < 1 / ((j : ℝ) + 1) / 2916 := by positivity
  obtain ⟨n, k, ⟨ψ, h1, h2, h3, h4⟩, hk1, hkn, hd⟩ := exists_near_root h hε
  have h5 := diam_le_of_omit h1 h2 h3 (h4 k hk1 hkn) (root_mem _)
  rw [diam_val] at h5
  refine ⟨n + 1, h5.trans_lt ?_⟩
  rw [lt_div_iff₀ (by norm_num)] at hd
  linarith

/-- **Functions of bounded energy for infinitely many levels are enough.** `W` has no holes: it contains a disc if it contains its circle. -/
theorem shrinks_of_energy {E : ℝ≥0∞} (hE : E ≠ ⊤) (h : ∀ N, ∃ n, N ≤ n ∧ ∃ (W : Set ℂ) (u : ℂ → ℝ), (∀ z r, sphere z r ⊆ W → closedBall z r ⊆ W) ∧ ContDiff ℝ 1 u ∧
    (∀ x ∈ T.copy (T.pre l (n + 1)), u x = 1) ∧ (∀ z ∉ W, u z = 0) ∧ ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ≤ E ∧ ∀ k, 1 ≤ k → k ≤ n → T.root (T.pre l k) ∉ W) :
    Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  refine shrinks_of_forall fun j => ?_
  set δ : ℝ := 1 / ((j : ℝ) + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  set b := δ / 3 with hb
  have hb0 : 0 < b := by positivity
  have hε : 0 < b * Real.exp (-(2 * π * (E.toReal + 1))) := by positivity
  obtain ⟨n, k, ⟨W, u, hW, hu, u1, u0, hen, hr⟩, hk1, hkn, hd⟩ := exists_near_root h hε
  refine ⟨n + 1, not_le.1 fun hlarge => ?_⟩
  obtain ⟨z, hz, hzr⟩ := root_mem (T.pre l (n + 1))
  rw [← hzr] at hd
  set y := T.root (T.pre l k) with hy
  have hyW : y ∉ W := hr k hk1 hkn
  have ha0 : 0 < dist y z := dist_pos.2 fun e => by have := u0 y hyW; rw [e, u1 z hz] at this; exact one_ne_zero this
  have hexp : Real.exp (-(2 * π * (E.toReal + 1))) ≤ 1 := Real.exp_le_one_iff.2 (by have := Real.pi_pos; have := ENNReal.toReal_nonneg (a := E); nlinarith)
  have hab : dist y z < b := hd.trans_le (mul_le_of_le_one_right hb0.le hexp)
  have h1 := log_le_energy hu ha0 hab (c := (z : ℂ))
    (fun r hr' => by
      obtain ⟨x, hx, hxr⟩ := exists_dist_eq (isPreconnected_copy (T.pre l (n + 1))) hz (c := z) (a := dist y z) (by rw [dist_self]; exact ha0.le) hr'.1 (by linarith [hr'.2]) hlarge
      exact ⟨x, hxr, u1 x hx⟩)
    fun r hr' => by
      by_contra hcon
      push Not at hcon
      exact hyW (hW z r (fun x hx => by by_contra hx'; exact hcon x hx (u0 x hx')) (mem_closedBall.2 hr'.1.le))
  have h2 : 2 * π * (E.toReal + 1) < Real.log (b / dist y z) := by
    rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ ha0]
    rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)] at hd
    linarith
  have h3 := ENNReal.toReal_mono hE (h1.trans hen)
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)) (by positivity)), div_le_iff₀ (by positivity)] at h3
  have := Real.pi_pos
  nlinarith

/-- **The same for charts**: `χ` maps an open set univalently onto a disc `B(ω, R)`, and the copy into the disc of half the radius. -/
theorem shrinks_of_charts (h : ∀ N, ∃ n, N ≤ n ∧ ∃ (D : Set ℂ) (χ : ℂ → ℂ) (ω : ℂ) (R : ℝ), 0 < R ∧ IsOpen D ∧ DifferentiableOn ℂ χ D ∧ InjOn χ D ∧ χ '' D = ball ω R ∧
    (∀ c ∈ T.copy (T.pre l (n + 1)), (c : ℂ) ∈ D ∧ ‖χ c - ω‖ ≤ R / 2) ∧ ∀ k, 1 ≤ k → k ≤ n → T.root (T.pre l k) ∉ D) : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  refine shrinks_of_discs fun N => ?_
  obtain ⟨n, hn, D, χ, ω, R, hR, hDo, hχ, hinj, himg, hK, hr⟩ := h N
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  obtain ⟨-, g, hg1, hg4, hg2, hg3⟩ := Foundations.Riem.exists_holomorphic_inverse hDo hχ hinj
  rw [himg] at hg1 hg3 hg4
  have haff : ∀ w ∈ ball (0 : ℂ) 1, ω + R * w ∈ ball ω R := fun w hw => Foundations.Koebe.affine_mem_ball hR hw
  have hgD : ∀ u ∈ ball ω R, g u ∈ D ∧ χ (g u) = u := fun u hu => ⟨hg4 hu, hg3 hu⟩
  refine ⟨n, hn, fun w => g (ω + R * w), hg1.comp (by fun_prop) haff, fun a ha b hb e => ?_, ?_, fun k h1 h2 => ?_⟩
  · have h1 := (hgD _ (haff a ha)).2
    rw [show g (ω + R * a) = g (ω + R * b) from e, (hgD _ (haff b hb)).2] at h1
    exact (mul_left_cancel₀ hRc (add_left_cancel h1)).symm
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨h1, h2⟩ := hK c hc
    refine ⟨(χ c - ω) / R, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]; linarith
    · show g (ω + R * ((χ c - ω) / R)) = c
      rw [mul_div_cancel₀ _ hRc, add_sub_cancel, hg2 h1]
  · rintro ⟨w, hw, e⟩
    exact hr k h1 h2 (e ▸ (hgD _ (haff w hw)).1)

end

end MLC.Necklace
