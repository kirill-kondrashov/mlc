import MlcUnconditional.StripInequality
import Mlc.Foundations.FDynCycleContinuation
import Mlc.Foundations.FDynTwoLimits

/-!
# One-sided rays and the inequality for parameters off the Mandelbrot set

Let `c ∉ M`, let `x` be the external angle of the critical value `c`, and let `2^n θ = θ` modulo 1. The ray `θ` can fall on the critical point or on one of its preimages; then it is broken, but on one side of it
there may be a sector of points of the exterior coordinate that is free of the slits at the preimages of the critical value.

* `repelling_of_not_mem_M`: for `c ∉ M` all periodic points are repelling.
* **`exists_sector`**: let the points `G(c) + 2πi (x - 2^j θ)`, `j ≥ 1`, modulo `2πi`, not be in the sector `{exp s | a < Im s < b}`. Then the exterior coordinate next to `θ` extends to the whole sector: there are holomorphic `E_j` on
  the strip `a < Im s < b` with `f_c(E_j(s)) = E_{j+1}(s + log 2)`, equal to the points of the rays above the critical level.
* **`exists_landing_of_strip`**: a backward orbit of holomorphic functions on a strip lands at a fixed point. This is for any entire function with repelling fixed points.
* **`broken_ray_inequality`**: the sector lands at a point `z` with `f_c^n(z) = z`, and `(f_c^n)'(z) = e^L` with `(b - a) |L|² ≤ 2π n log 2 · Re L`.
* **`one_sided_inequality`**: if no point `x - 2^j θ` modulo 1 is in `(0, g)`, this holds with `b - a = arctan (2π g / G(c))`.

The last statement is the inequality of G. Levin (formula (19) in arXiv:math/0702011, from his work of 1991), with the gap `g` in place of its lower bound `2^{-n}`. For `G(c) → 0` the constant is `4 n log 2`, twice the one for a ray
with both sides. The proofs here use the general `strip_inequality`, and nothing of the external project.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-! ## Periodic points off the Mandelbrot set -/

/-- An inverse branch of `f_c^n` on `{G < G(c)}`. -/
lemma exists_iterate_branch_of_not_mem (hM : c ∉ MandelbrotSet) (n : ℕ) {w : ℂ} (hw : ∀ j ≤ n, green_function c ((fc c)^[j] w) < green_function c c) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {x | green_function c x < green_function c c} ∧ MapsTo g {x | green_function c x < green_function c c} {x | green_function c x < green_function c c} ∧
      g ((fc c)^[n] w) = w ∧ ∀ x, green_function c x < green_function c c → (fc c)^[n] (g x) = x := by
  induction n with
  | zero => exact ⟨id, differentiableOn_id, mapsTo_id _, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨g, h1, h2, h3, h4⟩ := ih fun j hj => hw j (by omega)
    obtain ⟨g', k1, k2, k3, k4⟩ := exists_branch_of_not_mem hM (w := (fc c)^[n] w) (by rw [← Function.iterate_succ_apply' (fc c)]; exact hw (n + 1) le_rfl)
    refine ⟨g ∘ g', h1.comp k1 k2, h2.comp k2, ?_, fun x hx => ?_⟩
    · rw [Function.iterate_succ_apply', Function.comp_apply, k3, h3]
    · rw [Function.iterate_succ_apply', Function.comp_apply, h4 _ (k2 hx), k4 x hx]

lemma green_value (c : ℂ) : green_function c c = 2 * green_function c 0 := by
  have := PuzzleBase.green_iterate (c := c) 1 0
  rwa [Function.iterate_one, pow_one, show fc c 0 = c by simp [fc_eq]] at this

/-- **All periodic points are repelling, for `c ∉ M`.** -/
theorem repelling_of_not_mem_M (hM : c ∉ MandelbrotSet) {z : ℂ} {n : ℕ} (hn : 1 ≤ n) (hz : (fc c)^[n] z = z) : 1 < ‖deriv ((fc c)^[n]) z‖ := by
  have hG0 : 0 < green_function c 0 := green_zero_pos hM
  have hGc := green_value c
  set D : Set ℂ := {x | green_function c x < green_function c c} with hD
  have hDo : IsOpen D := isOpen_lt (continuous_green_function c) continuous_const
  have hGz : ∀ j, green_function c ((fc c)^[j] z) = 0 := fun j => by
    have h1 := PuzzleBase.green_iterate (c := c) n z
    rw [hz] at h1
    have h2 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
    have h3 : green_function c z = 0 := by
      have h4 : (2 ^ n - 1) * green_function c z = 0 := by linarith
      exact (mul_eq_zero.1 h4).resolve_left (by linarith)
    rw [PuzzleBase.green_iterate, h3, mul_zero]
  obtain ⟨g, hgd, hgm, hgz, hg⟩ := exists_iterate_branch_of_not_mem hM n (w := z) fun j _ => by rw [hGz, hGc]; linarith
  rw [hz] at hgz
  have hzD : z ∈ D := by show green_function c z < green_function c c; have := hGz 0; rw [Function.iterate_zero, id] at this; rw [this, hGc]; linarith
  -- the derivative of the branch
  have hgd' : HasDerivAt g (deriv g z) z := (hgd.differentiableAt (hDo.mem_nhds hzD)).hasDerivAt
  have hmul : deriv ((fc c)^[n]) z * deriv g z = 1 := by
    have h1 : HasDerivAt ((fc c)^[n] ∘ g) (deriv ((fc c)^[n]) z * deriv g z) z := by
      have h2 := (differentiable_iterate_fc c n (g z)).hasDerivAt
      rw [hgz] at h2
      exact HasDerivAt.comp z (by rw [hgz]; exact h2) hgd'
    have h2 : (fc c)^[n] ∘ g =ᶠ[𝓝 z] id := by filter_upwards [hDo.mem_nhds hzD] with y hy using hg y hy
    exact h1.unique ((hasDerivAt_id z).congr_of_eventuallyEq h2)
  by_contra hcon
  push Not at hcon
  have hgz1 : 1 ≤ ‖deriv g z‖ := by
    have h1 := congrArg norm hmul
    rw [norm_mul, norm_one] at h1
    nlinarith [norm_nonneg (deriv g z), norm_nonneg (deriv ((fc c)^[n]) z)]
  -- a limit of the iterates of the branch
  have hkm : ∀ k, MapsTo (g^[k]) D D := fun k => hgm.iterate k
  have hkd : ∀ k, DifferentiableOn ℂ (g^[k]) D := fun k => by
    induction k with
    | zero => exact differentiableOn_id
    | succ k ih => rw [Function.iterate_succ']; exact hgd.comp ih (hkm k)
  obtain ⟨u, φ, hφ, hlim, hud⟩ := MLC.Foundations.Riem.montel_of_bounded hDo hkd (M := max (48 * (1 + ‖c‖)) (Real.exp (green_function c c) + 1)) fun k x hx => norm_le_of_green_le c (le_of_lt (hkm k hx))
  have hkz : ∀ k, HasDerivAt (g^[k]) (deriv g z ^ k) z := fun k => HasDerivAt.iterate z hgd' hgz k
  have hud1 : 1 ≤ ‖deriv u z‖ := by
    have h1 := (hlim.deriv (Eventually.of_forall fun k => hkd _) hDo).tendsto_at hzD
    refine ge_of_tendsto h1.norm (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply]
    rw [(hkz _).deriv, norm_pow]; exact one_le_pow₀ hgz1
  -- the limit is open
  have hDc : IsPreconnected D := isPreconnected_sublevel_green (by linarith)
  have hopen := ((hud.analyticOnNhd hDo).is_constant_or_isOpen hDc).resolve_left (fun ⟨w, hw⟩ => by
    have : deriv u z = 0 := by
      have h1 : u =ᶠ[𝓝 z] fun _ => w := by filter_upwards [hDo.mem_nhds hzD] with y hy using hw y hy
      rw [h1.deriv_eq, deriv_const]
    rw [this, norm_zero] at hud1; linarith) D subset_rfl hDo
  -- its values are in the filled Julia set
  have hgr : ∀ k, ∀ x ∈ D, green_function c (g^[k] x) = green_function c x / 2 ^ (n * k) := fun k x hx => by
    have h1 : (fc c)^[n * k] (g^[k] x) = x := by
      rw [Function.iterate_mul]
      clear hφ
      induction k generalizing x with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hg _ (hkm k hx), ih x hx]
    have h2 := PuzzleBase.green_iterate (c := c) (n * k) (g^[k] x)
    rw [h1] at h2; rw [h2]; field_simp
  have huK : ∀ x ∈ D, green_function c (u x) = 0 := fun x hx => by
    have h1 := ((continuous_green_function c).tendsto (u x)).comp (hlim.tendsto_at hx)
    refine tendsto_nhds_unique h1 ?_
    have h2 : Tendsto (fun k => green_function c x / 2 ^ (n * φ k)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp ?_)
      exact (tendsto_id.const_mul_atTop' (by omega : 0 < n)).comp hφ.tendsto_atTop
    exact h2.congr fun k => (hgr _ x hx).symm
  -- a point of the basin
  obtain ⟨θ, hθ⟩ : ∃ y, green_function c y = 3 / 2 * green_function c 0 := ⟨dynRay c 0 (Real.exp (3 / 2 * green_function c 0)), by
    rw [green_dynRay (Real.exp_lt_exp.2 (by linarith)), Real.log_exp]⟩
  have hyD : θ ∈ D := by show green_function c θ < green_function c c; rw [hθ]; linarith
  have h1 := (hlim.tendsto_at hyD).eventually (hopen.mem_nhds (mem_image_of_mem u hyD))
  obtain ⟨k, w, hw, e⟩ := h1.exists
  have h2 := huK w hw
  rw [e, hgr _ θ hyD, hθ] at h2
  have : 0 < 3 / 2 * green_function c 0 / 2 ^ (n * φ k) := by positivity
  exact this.ne' h2

/-! ## Landing of a strip -/

/-- **A strip lands.** `E` is holomorphic on a strip, `F(E(s)) = E(s + T)`, and `E` is bounded to the left. The values are off a set `K`, and all limits of `E(s - kT)` are in `K`. If the fixed points of `F` are repelling, `E(s)` tends to one of
them for `Re s → -∞`, uniformly on the closed smaller strips. -/
theorem exists_landing_of_strip {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hrep : ∀ z, F z = z → 1 < ‖deriv F z‖) {K : Set ℂ} {E : ℂ → ℂ} {T a b B : ℝ} (hT : 0 < T) (hab : a < b)
    (hE : DifferentiableOn ℂ E {s | a < s.im ∧ s.im < b}) (hstep : ∀ s, a < s.im → s.im < b → F (E s) = E (s + T)) (hB : ∀ s, a < s.im → s.im < b → s.re < 1 → ‖E s‖ ≤ B)
    (hK : ∀ s, a < s.im → s.im < b → E s ∉ K) (hlimK : ∀ s, a < s.im → s.im < b → ∀ (φ : ℕ → ℕ) (v : ℂ), StrictMono φ → Tendsto (fun k => E (s - φ k * T)) atTop (𝓝 v) → v ∈ K) :
    ∃ z, F z = z ∧ ∀ a' b', a < a' → b' < b → ∀ V ∈ 𝓝 z, ∃ Y, ∀ s : ℂ, s.re < Y → a' ≤ s.im → s.im ≤ b' → E s ∈ V := by
  -- one closed strip
  have key : ∀ a' b', a < a' → a' < b' → b' < b → ∃ z, F z = z ∧ ∀ V ∈ 𝓝 z, ∃ Y, ∀ s : ℂ, s.re < Y → a' ≤ s.im → s.im ≤ b' → E s ∈ V := by
    intro a' b' ha' hab' hb'
    set U : Set ℂ := {s : ℂ | -(2 * T) - 1 < s.re} ∩ ({s : ℂ | s.re < 1} ∩ ({s : ℂ | a < s.im} ∩ {s : ℂ | s.im < b})) with hU
    have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))
    have hUc : IsPreconnected U := ((convex_halfSpace_re_gt _).inter ((convex_halfSpace_re_lt _).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)))).isPreconnected
    set ψ : ℕ → ℂ → ℂ := fun k s => E (s - k * T) with hψ
    have him : ∀ (s : ℂ) (k : ℕ), (s - k * T).im = s.im := fun s k => by simp
    have hre : ∀ (s : ℂ) (k : ℕ), (s - k * T).re = s.re - k * T := fun s k => by simp
    have hψd : ∀ k, DifferentiableOn ℂ (ψ k) U := fun k => hE.comp (by fun_prop) fun s hs => ⟨by rw [him]; exact hs.2.2.1, by rw [him]; exact hs.2.2.2⟩
    have hψB : ∀ k, ∀ s ∈ U, ‖ψ k s‖ ≤ B := fun k s hs => hB _ (by rw [him]; exact hs.2.2.1) (by rw [him]; exact hs.2.2.2) (by
      rw [hre]; have h1 : s.re < 1 := hs.2.1; have : (0 : ℝ) ≤ k * T := by positivity
      linarith)
    obtain ⟨u, φ, hφ, hlim, hud⟩ := MLC.Foundations.Riem.montel_of_bounded hUo hψd hψB
    have huK : ∀ s ∈ U, u s ∈ K := fun s hs => hlimK s hs.2.2.1 hs.2.2.2 φ (u s) hφ (hlim.tendsto_at hs)
    -- the limit is a constant
    obtain ⟨v, hv⟩ : ∃ v, ∀ s ∈ U, u s = v := by
      refine ((hud.analyticOnNhd hUo).is_constant_or_isOpen hUc).resolve_right fun hop => ?_
      have h1 := hop U subset_rfl hUo
      set s₀ : ℂ := (((a' + b') / 2 : ℝ) : ℂ) * I with hs₀
      have hs₀U : s₀ ∈ U := ⟨by simp [hs₀, mem_ofPred_eq]; linarith, by simp [hs₀, mem_ofPred_eq], by simp only [hs₀, mem_ofPred_eq]; simp; linarith, by simp only [hs₀, mem_ofPred_eq]; simp; linarith⟩
      obtain ⟨k, w, hw, e⟩ := ((hlim.tendsto_at hs₀U).eventually (h1.mem_nhds (mem_image_of_mem u hs₀U))).exists
      refine hK (s₀ - φ k * T) (by rw [him]; exact hs₀U.2.2.1) (by rw [him]; exact hs₀U.2.2.2) ?_
      have h2 := huK w hw
      rw [e] at h2; exact h2
    -- the constant is a fixed point
    set C : Set ℂ := Icc (-T) 0 ×ℂ Icc a' b' with hC
    have hCU : C ⊆ U := fun s hs => by
      have q1 : -T ≤ s.re := hs.1.1
      have q2 : s.re ≤ 0 := hs.1.2
      have q3 : a' ≤ s.im := hs.2.1
      have q4 : s.im ≤ b' := hs.2.2
      exact ⟨by show -(2 * T) - 1 < s.re; linarith, by show s.re < 1; linarith, by show a < s.im; linarith, by show s.im < b; linarith⟩
    have hCc : IsCompact C := isCompact_Icc.reProdIm isCompact_Icc
    have hCpre : IsPreconnected C := (((convex_Icc (-T) (0 : ℝ)).is_linear_preimage (f := Complex.re) ⟨fun _ _ => rfl, fun _ _ => by simp⟩).inter ((convex_Icc a' b').is_linear_preimage (f := Complex.im) ⟨fun _ _ => rfl, fun _ _ => by simp⟩)).isPreconnected
    have hψstep : ∀ k, ∀ s ∈ U, F (ψ (k + 1) s) = ψ k s := fun k s hs => by
      show F (E (s - (k + 1 : ℕ) * T)) = E (s - k * T)
      rw [hstep _ (by rw [him]; exact hs.2.2.1) (by rw [him]; exact hs.2.2.2)]
      congr 1; push_cast; ring
    have hfix : F v = v := by
      set s₁ : ℂ := ((-T : ℝ) : ℂ) + (((a' + b') / 2 : ℝ) : ℂ) * I with hs₁
      have h1 : s₁ ∈ C := ⟨by simp [hs₁, hT.le], by simp only [hs₁, mem_preimage]; simp; constructor <;> linarith⟩
      have h0 : s₁ + T ∈ C := ⟨by simp [hs₁, hT.le], by simp only [hs₁, mem_preimage]; simp; constructor <;> linarith⟩
      have e1 := (hlim.tendsto_at (hCU h1)); rw [hv _ (hCU h1)] at e1
      have e2 := (hlim.tendsto_at (hCU h0)); rw [hv _ (hCU h0)] at e2
      refine tendsto_nhds_unique ((hF.continuous.tendsto v).comp e1) (e2.congr fun k => ?_)
      show E _ = F (E _)
      rw [hstep _ (by rw [him]; exact (hCU h1).2.2.1) (by rw [him]; exact (hCU h1).2.2.2)]
      congr 1; ring
    -- the inverse branch at the fixed point follows the strip
    obtain ⟨g, R, κ, Br⟩ := exists_repBranch_of_entire hF hfix (hrep v hfix)
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, ∀ s ∈ C, ψ k₀ s ∈ ball v R := by
      have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).1 hlim C hCU hCc
      obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.1 h1 R Br.hR).exists
      exact ⟨φ j, fun s hs => by have := hj s hs; rw [hv s (hCU hs), dist_comm] at this; exact this⟩
    have hfol : ∀ i, ∀ s ∈ C, ψ (k₀ + i) s ∈ ball v R ∧ ψ (k₀ + i) s = g^[i] (ψ k₀ s) := fun i => by
      induction i with
      | zero => exact fun s hs => ⟨hk₀ s hs, rfl⟩
      | succ i ih =>
        have hcs : ContinuousOn (ψ (k₀ + (i + 1))) C := ((hψd _).continuousOn).mono hCU
        have hcg : ContinuousOn (fun s => g (ψ (k₀ + i) s)) C := Br.continuousOn.comp (((hψd _).continuousOn).mono hCU) fun s hs => (ih s hs).1
        have hsq : ∀ s ∈ C, F (ψ (k₀ + (i + 1)) s) = ψ (k₀ + i) s := fun s hs => hψstep _ s (hCU hs)
        -- the points where the two agree
        have heq : ∀ s ∈ C, ψ (k₀ + (i + 1)) s = g (ψ (k₀ + i) s) := by
          have hpre : C ⊆ {s | ∃ W ∈ 𝓝 s, ∀ y ∈ W ∩ C, ψ (k₀ + (i + 1)) y = g (ψ (k₀ + i) y)} := by
            set A₁ := {s | ∃ W ∈ 𝓝 s, ∀ y ∈ W ∩ C, ψ (k₀ + (i + 1)) y = g (ψ (k₀ + i) y)} with hA₁
            set A₂ := {s | ∃ W ∈ 𝓝 s, ∀ y ∈ W ∩ C, ψ (k₀ + (i + 1)) y ≠ g (ψ (k₀ + i) y)} with hA₂
            have hA₁o : IsOpen A₁ := isOpen_iff_mem_nhds.2 fun s ⟨W, hW, h⟩ => by filter_upwards [eventually_mem_nhds_iff.2 hW] with y hy using ⟨W, hy, h⟩
            have hA₂o : IsOpen A₂ := isOpen_iff_mem_nhds.2 fun s ⟨W, hW, h⟩ => by filter_upwards [eventually_mem_nhds_iff.2 hW] with y hy using ⟨W, hy, h⟩
            have hdisj : Disjoint (C ∩ A₁) (C ∩ A₂) := disjoint_left.2 fun s ⟨hs, W, hW, h⟩ ⟨_, W', hW', h'⟩ => h' s ⟨mem_of_mem_nhds hW', hs⟩ (h s ⟨mem_of_mem_nhds hW, hs⟩)
            have hcov : C ⊆ A₁ ∪ A₂ := fun s hs => by
              by_cases h : ψ (k₀ + (i + 1)) s = g (ψ (k₀ + i) s)
              · left
                have h1 : ∀ᶠ y in 𝓝[C] s, ψ (k₀ + (i + 1)) y ∈ ball v R := (hcs s hs).eventually (isOpen_ball.mem_nhds (by rw [h]; exact Br.maps _ (ih s hs).1))
                obtain ⟨W, hW, hW'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
                exact ⟨W, hW, fun y hy => Br.inj (hW' hy) (Br.maps _ (ih y hy.2).1) (by rw [hsq y hy.2, Br.right _ (ih y hy.2).1])⟩
              · right
                have h1 : ∀ᶠ y in 𝓝[C] s, ψ (k₀ + (i + 1)) y ≠ g (ψ (k₀ + i) y) := by
                  have h2 := ((hcs s hs).sub (hcg s hs)).eventually (isOpen_ne.mem_nhds (sub_ne_zero.2 h))
                  filter_upwards [h2] with y hy using sub_ne_zero.1 hy
                obtain ⟨W, hW, hW'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
                exact ⟨W, hW, fun y hy => hW' hy⟩
            -- they agree on the right side of the rectangle
            set s₂ : ℂ := (((a' + b') / 2 : ℝ) : ℂ) * I with hs₂
            have h2 : s₂ ∈ C := ⟨by simp [hs₂, hT.le], by simp only [hs₂, mem_preimage]; simp; constructor <;> linarith⟩
            have h3 : s₂ - T ∈ C := ⟨by simp [hs₂, hT.le], by simp only [hs₂, mem_preimage]; simp; constructor <;> linarith⟩
            have h4 : ψ (k₀ + (i + 1)) s₂ = g (ψ (k₀ + i) s₂) := by
              have h5 : ψ (k₀ + (i + 1)) s₂ = ψ (k₀ + i) (s₂ - T) := by
                show E _ = E _; congr 1; push_cast; ring
              refine Br.inj (by rw [h5]; exact (ih _ h3).1) (Br.maps _ (ih _ h2).1) (by rw [hsq _ h2, Br.right _ (ih _ h2).1])
            have h5 : s₂ ∈ A₁ := (hcov h2).resolve_right fun ⟨W, hW, h⟩ => h s₂ ⟨mem_of_mem_nhds hW, h2⟩ h4
            intro s hs
            by_contra hs'
            obtain ⟨y, hy, hy1, hy2⟩ := hCpre A₁ A₂ hA₁o hA₂o hcov ⟨s₂, h2, h5⟩ ⟨s, hs, (hcov hs).resolve_left hs'⟩
            exact disjoint_left.1 hdisj ⟨hy, hy1⟩ ⟨hy, hy2⟩
          exact fun s hs => by obtain ⟨W, hW, h⟩ := hpre hs; exact h s ⟨mem_of_mem_nhds hW, hs⟩
        exact fun s hs => by
          have h1 := heq s hs
          refine ⟨by rw [h1]; exact Br.maps _ (ih s hs).1, by rw [h1, (ih s hs).2, Function.iterate_succ_apply']⟩
    refine ⟨v, hfix, fun V hV => ?_⟩
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨N, hN⟩ : ∃ N, ∀ i, N ≤ i → κ ^ i * R < ε := by
      have h1 : Tendsto (fun i => κ ^ i * R) atTop (𝓝 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one Br.hκ0 Br.hκ).mul_const R
      exact eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
    refine ⟨-((k₀ + N : ℕ) * T), fun s hs hs1 hs2 => hεV ?_⟩
    -- the rectangle that contains `s`
    set k := ⌊-s.re / T⌋₊ with hk
    have hneg : 0 ≤ -s.re / T := div_nonneg (by have : (0 : ℝ) ≤ (k₀ + N : ℕ) * T := by positivity
                                                linarith) hT.le
    have hk1 : k * T ≤ -s.re := (le_div_iff₀ hT).1 (Nat.floor_le hneg)
    have hk2 : -s.re < (k + 1) * T := (div_lt_iff₀ hT).1 (Nat.lt_floor_add_one _)
    have hkN : k₀ + N ≤ k := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hT]; linarith
    obtain ⟨i, hi⟩ : ∃ i, k = k₀ + i := ⟨k - k₀, by omega⟩
    rw [hi] at hk1 hk2
    have h1 : s + ((k₀ + i : ℕ) : ℂ) * T ∈ C := by
      have r1 : (s + ((k₀ + i : ℕ) : ℂ) * T).re = s.re + (k₀ + i : ℕ) * T := by simp
      have r2 : (s + ((k₀ + i : ℕ) : ℂ) * T).im = s.im := by simp
      exact ⟨by rw [mem_preimage, r1]; constructor <;> linarith, by rw [mem_preimage, r2]; exact ⟨hs1, hs2⟩⟩
    have h2 : E s = ψ (k₀ + i) (s + ((k₀ + i : ℕ) : ℂ) * T) := by show E s = E _; congr 1; ring
    rw [h2, (hfol i _ h1).2, mem_ball, dist_eq_norm]
    exact (Br.norm_iter_le (hk₀ _ h1) i).trans_lt (hN i (by omega))
  -- the point does not depend on the smaller strip
  set mid := (a + b) / 2 with hmid
  obtain ⟨z, hz, hz1⟩ := key ((a + mid) / 2) ((b + mid) / 2) (by linarith) (by linarith) (by linarith)
  refine ⟨z, hz, fun a' b' ha' hb' V hV => ?_⟩
  obtain ⟨z', hz', hz1'⟩ := key (min a' ((a + mid) / 2)) (max b' ((b + mid) / 2)) (lt_min ha' (by linarith)) ((min_le_right _ _).trans_lt ((by linarith : (a + mid) / 2 < (b + mid) / 2).trans_le (le_max_right _ _)))
    (max_lt hb' (by linarith))
  have e : z' = z := by
    by_contra hne
    obtain ⟨V₁, V₂, o1, o2, m1, m2, hd⟩ := t2_separation hne
    obtain ⟨Y₁, h1⟩ := hz1' V₁ (o1.mem_nhds m1)
    obtain ⟨Y₂, h2⟩ := hz1 V₂ (o2.mem_nhds m2)
    set s : ℂ := ((min Y₁ Y₂ - 1 : ℝ) : ℂ) + (mid : ℂ) * I with hs
    have r1 : s.re = min Y₁ Y₂ - 1 := by simp [hs]
    have r2 : s.im = mid := by simp [hs]
    exact disjoint_left.1 hd (h1 s (by rw [r1]; linarith [min_le_left Y₁ Y₂]) (by rw [r2]; exact (min_le_right _ _).trans (by linarith)) (by rw [r2]; exact le_trans (by linarith) (le_max_right _ _)))
      (h2 s (by rw [r1]; linarith [min_le_right Y₁ Y₂]) (by rw [r2]; linarith) (by rw [r2]; linarith))
  obtain ⟨Y, hY⟩ := hz1' V (by rw [e]; exact hV)
  exact ⟨Y, fun s h1 h2 h3 => hY s h1 ((min_le_left _ _).trans h2) (h3.trans (le_max_left _ _))⟩

/-! ## The sector next to a ray -/

lemma im_shift (s : ℂ) (t : ℝ) : (s + (t : ℂ)).im = s.im := by rw [add_im, ofReal_im, add_zero]
lemma re_shift (s : ℂ) (t : ℝ) : (s + (t : ℂ)).re = s.re + t := by rw [add_re, ofReal_re]

lemma rayF_eq_dynRay (c : ℂ) (θ : ℝ) (s : ℂ) : rayF c θ s = dynRay c (θ + (exp s).im / (2 * π)) (Real.exp (exp s).re) := by
  unfold rayF dynRay paraRayPt
  congr 1
  rw [ofReal_exp, ← Complex.exp_add]
  congr 1
  conv_lhs => rw [← re_add_im (exp s)]
  have : (2 * π * (θ + (exp s).im / (2 * π)) : ℝ) = 2 * π * θ + (exp s).im := by field_simp
  rw [this]; push_cast; ring

variable {θ : ℝ} {s : ℂ}

lemma green_rayF (hs : green_function c 0 < (exp s).re) : green_function c (rayF c θ s) = (exp s).re := by
  rw [rayF_eq_dynRay, green_dynRay (Real.exp_lt_exp.2 hs), Real.log_exp]

lemma exp_add_log_two (s : ℂ) : exp (s + (Real.log 2 : ℝ)) = 2 * exp s := by
  rw [Complex.exp_add, ← ofReal_exp, Real.exp_log two_pos]; push_cast; ring

lemma fc_rayF (hs : green_function c 0 < (exp s).re) : fc c (rayF c θ s) = rayF c (2 * θ) (s + (Real.log 2 : ℝ)) := by
  rw [rayF_eq_dynRay, fc_dynRay (Real.exp_lt_exp.2 hs), rayF_eq_dynRay, exp_add_log_two, ← Real.exp_nat_mul]
  have h1 : (2 * exp s).re = 2 * (exp s).re := by simp
  have h2 : (2 * exp s).im = 2 * (exp s).im := by simp
  rw [h1, h2]; congr 1
  · ring

lemma exp_mem_Omc {w : ℂ} (hw : green_function c 0 < w.re) : exp w ∈ Omc c := by
  show Real.exp (green_function c 0) < ‖exp w‖
  rw [Complex.norm_exp]; exact Real.exp_lt_exp.2 hw

lemma rayF_mem_Omc (hs : green_function c 0 < (exp s).re) : exp (((2 * π * θ : ℝ) : ℂ) * I + exp s) ∈ Omc c := by
  show Real.exp (green_function c 0) < ‖exp (((2 * π * θ : ℝ) : ℂ) * I + exp s)‖
  rw [Complex.norm_exp, ray_arg_re]; exact Real.exp_lt_exp.2 hs

lemma differentiableAt_rayF (hs : green_function c 0 < (exp s).re) : DifferentiableAt ℂ (rayF c θ) s := by
  have h1 := (differentiableOn_psiU c).differentiableAt ((isOpen_Omc c).mem_nhds (rayF_mem_Omc (θ := θ) hs))
  exact DifferentiableAt.comp s h1 (by fun_prop)

lemma rayF_congr_int (c : ℂ) (θ : ℝ) (m : ℤ) (s : ℂ) : rayF c (θ + m) s = rayF c θ s := by
  rw [rayF_eq_dynRay, rayF_eq_dynRay, show θ + m + (exp s).im / (2 * π) = θ + (exp s).im / (2 * π) + m by ring, dynRay_add_int c _ _ (Real.exp_pos _)]

/-- Points of the exterior coordinate are equal only if the coordinates are. -/
lemma rayF_inj {θ' : ℝ} {s' : ℂ} (hs : green_function c 0 < (exp s).re) (hs' : green_function c 0 < (exp s').re) (h : rayF c θ s = rayF c θ' s') :
    ∃ m : ℤ, exp s = exp s' + 2 * π * I * (θ' - θ + m) := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (psiU_injOn (rayF_mem_Omc hs) (rayF_mem_Omc hs') h)
  exact ⟨m, by push_cast at hm; linear_combination hm⟩

section sector
variable {a b : ℝ}

/-- The part of the strip to the right of `Y`. -/
def halfStrip (a b Y : ℝ) : Set ℂ := {s : ℂ | Y < s.re} ∩ ({s : ℂ | a < s.im} ∩ {s : ℂ | s.im < b})

lemma isOpen_halfStrip (a b Y : ℝ) : IsOpen (halfStrip a b Y) := (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const))

lemma convex_halfStrip (a b Y : ℝ) : Convex ℝ (halfStrip a b Y) := (convex_halfSpace_re_gt _).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))

/-- The part above the critical level is connected. -/
lemma isPreconnected_top (ha : -(π / 2) < a) (hb : b < π / 2) {κ : ℝ} (hκ : 0 < κ) (Y : ℝ) : IsPreconnected (halfStrip a b Y ∩ {s : ℂ | κ < (exp s).re}) := by
  set g : ℝ → ℝ := fun v => max Y (Real.log (κ / Real.cos v)) with hg
  have hcos : ∀ v ∈ Ioo a b, 0 < Real.cos v := fun v hv => Real.cos_pos_of_mem_Ioo ⟨ha.trans hv.1, hv.2.trans hb⟩
  have hgc : ContinuousOn g (Ioo a b) := continuousOn_const.sup ((continuousOn_const.div Real.continuous_cos.continuousOn fun v hv => (hcos v hv).ne').log fun v hv => (div_pos hκ (hcos v hv)).ne')
  have e : halfStrip a b Y ∩ {s : ℂ | κ < (exp s).re} = (fun q : ℝ × ℝ => ((q.1 + g q.2 : ℝ) : ℂ) + (q.2 : ℂ) * I) '' (Ioi 0 ×ˢ Ioo a b) := by
    ext s
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      have h1 : Y < s.re := h1
      have h4 : κ < (exp s).re := h4
      have hv : s.im ∈ Ioo a b := ⟨h2, h3⟩
      refine ⟨(s.re - g s.im, s.im), ⟨?_, hv⟩, by simp only [sub_add_cancel]; exact re_add_im s⟩
      show 0 < s.re - g s.im
      rw [sub_pos]
      refine max_lt h1 ?_
      rw [Real.log_lt_iff_lt_exp (div_pos hκ (hcos _ hv)), div_lt_iff₀ (hcos _ hv)]
      rwa [Complex.exp_re] at h4
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have hu : 0 < u := hu
      have r1 : (((u + g v : ℝ) : ℂ) + (v : ℂ) * I).re = u + g v := by simp
      have r2 : (((u + g v : ℝ) : ℂ) + (v : ℂ) * I).im = v := by simp
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · show Y < (((u + g v : ℝ) : ℂ) + (v : ℂ) * I).re
        rw [r1]; linarith [le_max_left Y (Real.log (κ / Real.cos v))]
      · show a < (((u + g v : ℝ) : ℂ) + (v : ℂ) * I).im
        rw [r2]; exact hv.1
      · show (((u + g v : ℝ) : ℂ) + (v : ℂ) * I).im < b
        rw [r2]; exact hv.2
      · show κ < (exp (((u + g v : ℝ) : ℂ) + (v : ℂ) * I)).re
        rw [Complex.exp_re, r1, r2, ← div_lt_iff₀ (hcos v hv), ← Real.log_lt_iff_lt_exp (div_pos hκ (hcos v hv))]
        linarith [le_max_right Y (Real.log (κ / Real.cos v))]
  rw [e]
  refine (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ ?_
  have h1 : ContinuousOn (fun q : ℝ × ℝ => g q.2) (Ioi 0 ×ˢ Ioo a b) := hgc.comp continuousOn_snd fun q hq => hq.2
  exact (continuous_ofReal.comp_continuousOn (continuousOn_fst.add h1)).add (by fun_prop)

/-- A point far to the right, above the critical level. -/
lemma exists_top (ha : -(π / 2) < a) (hab : a < b) (hb : b < π / 2) (κ Y : ℝ) : ∃ s ∈ halfStrip a b Y, κ < (exp s).re := by
  have hc : 0 < Real.cos ((a + b) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set u := max Y ((|κ| + 1) / Real.cos ((a + b) / 2)) + 1 with hu
  set s : ℂ := (u : ℂ) + (((a + b) / 2 : ℝ) : ℂ) * I with hs
  have r1 : s.re = u := by simp [hs]
  have r2 : s.im = (a + b) / 2 := by simp only [hs]; simp
  refine ⟨s, ⟨?_, ?_, ?_⟩, ?_⟩
  · show Y < s.re; rw [r1, hu]; linarith [le_max_left Y ((|κ| + 1) / Real.cos ((a + b) / 2))]
  · show a < s.im; rw [r2]; linarith
  · show s.im < b; rw [r2]; linarith
  · rw [Complex.exp_re, r1, r2]
    have h1 : (|κ| + 1) / Real.cos ((a + b) / 2) ≤ u := by rw [hu]; linarith [le_max_right Y ((|κ| + 1) / Real.cos ((a + b) / 2))]
    have h2 : |κ| + 1 ≤ u * Real.cos ((a + b) / 2) := (div_le_iff₀ hc).1 h1
    have h3 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    nlinarith [le_abs_self κ]

/-- The extension over a half strip: the family `E j` for the angles `2^j θ`. -/
def ExtOn (c : ℂ) (θ a b Y : ℝ) (E : ℕ → ℂ → ℂ) : Prop :=
  ∀ j, DifferentiableOn ℂ (E j) (halfStrip a b Y) ∧ (∀ s ∈ halfStrip a b Y, green_function c 0 < (exp s).re → E j s = rayF c (2 ^ j * θ) s) ∧ ∀ s ∈ halfStrip a b Y, green_function c (E j s) = (exp s).re

lemma ExtOn.unique (ha : -(π / 2) < a) (hab : a < b) (hb : b < π / 2) {Y Y' : ℝ} {E E' : ℕ → ℂ → ℂ} (h : ExtOn c θ a b Y E) (h' : ExtOn c θ a b Y' E') (j : ℕ) {s : ℂ} (hs : s ∈ halfStrip a b Y)
    (hs' : s ∈ halfStrip a b Y') : E j s = E' j s := by
  have hsub : halfStrip a b (max Y Y') ⊆ halfStrip a b Y := fun x hx => ⟨(le_max_left Y Y').trans_lt (show max Y Y' < x.re from hx.1), hx.2⟩
  have hsub' : halfStrip a b (max Y Y') ⊆ halfStrip a b Y' := fun x hx => ⟨(le_max_right Y Y').trans_lt (show max Y Y' < x.re from hx.1), hx.2⟩
  obtain ⟨p, hp, hpt⟩ := exists_top ha hab hb (green_function c 0) (max Y Y')
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (((h j).1.mono hsub).analyticOnNhd (isOpen_halfStrip _ _ _)) (((h' j).1.mono hsub').analyticOnNhd (isOpen_halfStrip _ _ _))
    (convex_halfStrip _ _ _).isPreconnected hp ?_ ⟨show max Y Y' < s.re from max_lt hs.1 hs'.1, hs.2⟩
  have hexp : Continuous fun x : ℂ => (exp x).re := continuous_re.comp Complex.continuous_exp
  filter_upwards [(isOpen_halfStrip _ _ _).mem_nhds hp, (isOpen_lt continuous_const hexp).mem_nhds hpt] with x hx hxt
  rw [(h j).2.1 x (hsub hx) hxt, (h' j).2.1 x (hsub' hx) hxt]

/-- **One step down.** The slit of the critical value is not in the sectors of the images. -/
lemma ExtOn.step (hM : c ∉ MandelbrotSet) (ha : -(π / 2) < a) (hab : a < b) (hb : b < π / 2) {x : ℝ} (hx : dynRay c x (Real.exp (green_function c c)) = c)
    (H : ∀ s : ℂ, a < s.im → s.im < b → ∀ j : ℕ, 1 ≤ j → ∀ m : ℤ, exp s ≠ green_function c c + 2 * π * I * (x - 2 ^ j * θ + m)) {Y : ℝ} {E : ℕ → ℂ → ℂ} (h : ExtOn c θ a b Y E) :
    ∃ E', ExtOn c θ a b (Y - Real.log 2) E' := by
  have hG0 : 0 < green_function c 0 := green_zero_pos hM
  have hGc := green_value c
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp : Continuous fun x : ℂ => (exp x).re := continuous_re.comp Complex.continuous_exp
  have hsh : ∀ s ∈ halfStrip a b (Y - Real.log 2), s + (Real.log 2 : ℝ) ∈ halfStrip a b Y := fun s hs => by
    have h1 : Y - Real.log 2 < s.re := hs.1
    have h2 : a < s.im := hs.2.1
    have h3 : s.im < b := hs.2.2
    exact ⟨by show Y < (s + (Real.log 2 : ℝ)).re; rw [add_re, ofReal_re]; linarith, by show a < (s + (Real.log 2 : ℝ)).im; rw [im_shift]; exact h2, by show (s + (Real.log 2 : ℝ)).im < b; rw [im_shift]; exact h3⟩
  have key : ∀ j, ∃ e : ℂ → ℂ, DifferentiableOn ℂ e (halfStrip a b (Y - Real.log 2)) ∧ (∀ s ∈ halfStrip a b (Y - Real.log 2), green_function c 0 < (exp s).re → e s = rayF c (2 ^ j * θ) s) ∧
      ∀ s ∈ halfStrip a b (Y - Real.log 2), green_function c (e s) = (exp s).re := fun j => by
    set S := halfStrip a b (Y - Real.log 2) with hS
    have hSo : IsOpen S := isOpen_halfStrip _ _ _
    obtain ⟨p, hp, hpt⟩ := exists_top ha hab hb (green_function c 0) (Y - Real.log 2)
    have hu : DifferentiableOn ℂ (fun s => E (j + 1) (s + (Real.log 2 : ℝ)) - c) S := ((h (j + 1)).1.comp (by fun_prop) hsh).sub_const _
    have hexp2 : ∀ s : ℂ, (exp (s + (Real.log 2 : ℝ))).re = 2 * (exp s).re := fun s => by rw [exp_add_log_two]; simp
    -- the critical value is not taken
    have hne : ∀ s ∈ S, E (j + 1) (s + (Real.log 2 : ℝ)) - c ≠ 0 := fun s hs h0 => by
      have h1 := sub_eq_zero.1 h0
      have h2 := (h (j + 1)).2.2 _ (hsh s hs)
      rw [h1] at h2
      have h3 : green_function c 0 < (exp (s + (Real.log 2 : ℝ))).re := by rw [← h2, hGc]; linarith
      rw [(h (j + 1)).2.1 _ (hsh s hs) h3, rayF_eq_dynRay, ← h2] at h1
      have h4 : dynRay c (2 ^ (j + 1) * θ + (exp (s + (Real.log 2 : ℝ))).im / (2 * π)) (Real.exp (green_function c c)) = dynRay c x (Real.exp (green_function c c)) := h1.trans hx.symm
      have hE : Real.exp (green_function c 0) < Real.exp (green_function c c) := Real.exp_lt_exp.2 (by rw [hGc]; linarith)
      obtain ⟨-, m, hm⟩ := (paraRayPt_eq_iff (Real.exp_pos _) (Real.exp_pos _)).1 (psiU_injOn (paraRayPt_mem_Omc hE) (paraRayPt_mem_Omc hE) h4)
      refine H (s + (Real.log 2 : ℝ)) (hsh s hs).2.1 (hsh s hs).2.2 (j + 1) (by omega) m ?_
      apply Complex.ext
      · have h6 : ((green_function c c : ℂ) + 2 * π * I * (x - 2 ^ (j + 1) * θ + m)) = (green_function c c : ℂ) + ((2 * π * (x - 2 ^ (j + 1) * θ + m) : ℝ) : ℂ) * I := by push_cast; ring
        rw [← h2, h6]; simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring
      · have h5 : (exp (s + (Real.log 2 : ℝ))).im = 2 * π * (x - 2 ^ (j + 1) * θ + m) := by
          have hpi := Real.pi_pos
          field_simp at hm
          linarith
        have h6 : ((green_function c c : ℂ) + 2 * π * I * (x - 2 ^ (j + 1) * θ + m)) = (green_function c c : ℂ) + ((2 * π * (x - 2 ^ (j + 1) * θ + m) : ℝ) : ℂ) * I := by push_cast; ring
        rw [h5, h6]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re]; ring
    obtain ⟨r, hrd, hr⟩ := MLC.Foundations.Riem.exists_sqrt_of_isSimplyConnected hSo (MLC.Foundations.Riem.isSimplyConnected_of_convex (convex_halfStrip _ _ _) ⟨p, hp⟩) hu hne
    -- the sign
    have hA : IsPreconnected (S ∩ {s : ℂ | green_function c 0 < (exp s).re}) := isPreconnected_top ha hb hG0 _
    have hray0 : ∀ s, green_function c 0 < (exp s).re → rayF c (2 ^ j * θ) s ≠ 0 := fun s hs h0 => by
      have := green_rayF (θ := 2 ^ j * θ) hs
      rw [h0] at this; linarith
    have hfcr : ∀ s ∈ S, fc c (r s) = E (j + 1) (s + (Real.log 2 : ℝ)) := fun s hs => by rw [fc_eq, hr s hs]; ring
    have hsq : EqOn (r ^ 2) ((rayF c (2 ^ j * θ)) ^ 2) (S ∩ {s : ℂ | green_function c 0 < (exp s).re}) := fun s ⟨hs, hst⟩ => by
      have hst : green_function c 0 < (exp s).re := hst
      show r s ^ 2 = rayF c (2 ^ j * θ) s ^ 2
      have h1 := fc_rayF (θ := 2 ^ j * θ) hst
      rw [fc_eq] at h1
      rw [hr s hs, (h (j + 1)).2.1 _ (hsh s hs) (by rw [hexp2]; linarith), pow_succ', mul_assoc]
      linear_combination -h1
    have hsign := hA.eq_or_eq_neg_of_sq_eq (hrd.continuousOn.mono inter_subset_left) (fun s hs => (differentiableAt_rayF hs.2).continuousAt.continuousWithinAt) hsq fun {s} hs => hray0 s hs.2
    have hgreen : ∀ e : ℂ → ℂ, (∀ s ∈ S, fc c (e s) = E (j + 1) (s + (Real.log 2 : ℝ))) → ∀ s ∈ S, green_function c (e s) = (exp s).re := fun e he s hs => by
      have h1 := PuzzleBase.green_iterate (c := c) 1 (e s)
      rw [Function.iterate_one, he s hs, (h (j + 1)).2.2 _ (hsh s hs), hexp2] at h1
      linarith
    rcases hsign with h1 | h1
    · exact ⟨r, hrd, fun s hs hst => h1 ⟨hs, hst⟩, hgreen r hfcr⟩
    · refine ⟨fun s => -r s, hrd.neg, fun s hs hst => ?_, hgreen _ fun s hs => by rw [fc_neg]; exact hfcr s hs⟩
      have h2 : r s = -rayF c (2 ^ j * θ) s := h1 ⟨hs, hst⟩
      show -r s = _
      rw [h2, neg_neg]
  choose e he using key
  exact ⟨e, he⟩

/-- **The sector next to a ray.** -/
theorem exists_sector (hM : c ∉ MandelbrotSet) (ha : -(π / 2) < a) (hab : a < b) (hb : b < π / 2) {x : ℝ} (hx : dynRay c x (Real.exp (green_function c c)) = c)
    (H : ∀ s : ℂ, a < s.im → s.im < b → ∀ j : ℕ, 1 ≤ j → ∀ m : ℤ, exp s ≠ green_function c c + 2 * π * I * (x - 2 ^ j * θ + m)) :
    ∃ E : ℕ → ℂ → ℂ, ∀ j, DifferentiableOn ℂ (E j) {s | a < s.im ∧ s.im < b} ∧ (∀ s, a < s.im → s.im < b → green_function c 0 < (exp s).re → E j s = rayF c (2 ^ j * θ) s) ∧
      (∀ s, a < s.im → s.im < b → green_function c (E j s) = (exp s).re) ∧ ∀ s, a < s.im → s.im < b → fc c (E j s) = E (j + 1) (s + (Real.log 2 : ℝ)) := by
  have hG0 : 0 < green_function c 0 := green_zero_pos hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp : Continuous fun x : ℂ => (exp x).re := continuous_re.comp Complex.continuous_exp
  -- the start
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀, ∀ s ∈ halfStrip a b Y₀, green_function c 0 < (exp s).re := by
    set m := min (Real.cos a) (Real.cos b) with hm
    have hm0 : 0 < m := lt_min (Real.cos_pos_of_mem_Ioo ⟨ha, by linarith⟩) (Real.cos_pos_of_mem_Ioo ⟨by linarith, hb⟩)
    refine ⟨Real.log (green_function c 0 / m), fun s hs => ?_⟩
    have h1 : Real.log (green_function c 0 / m) < s.re := hs.1
    have h2 : a < s.im := hs.2.1
    have h3 : s.im < b := hs.2.2
    rw [Real.log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hm0] at h1
    have h4 : m ≤ Real.cos s.im := by
      rcases le_total 0 s.im with h5 | h5
      · exact (min_le_right _ _).trans (Real.cos_le_cos_of_nonneg_of_le_pi h5 (by linarith [Real.pi_pos]) h3.le)
      · refine (min_le_left _ _).trans ?_
        rw [← Real.cos_neg a, ← Real.cos_neg s.im]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
    rw [Complex.exp_re]
    exact h1.trans_le (by gcongr)
  have hstart : ExtOn c θ a b Y₀ fun j => rayF c (2 ^ j * θ) := fun j =>
    ⟨fun s hs => (differentiableAt_rayF (hY₀ s hs)).differentiableWithinAt, fun _ _ _ => rfl, fun s hs => green_rayF (hY₀ s hs)⟩
  have hall : ∀ k : ℕ, ∃ E, ExtOn c θ a b (Y₀ - k * Real.log 2) E := fun k => by
    induction k with
    | zero => exact ⟨_, by simpa using hstart⟩
    | succ k ih =>
      obtain ⟨E, hE⟩ := ih
      obtain ⟨E', hE'⟩ := hE.step hM ha hab hb hx H
      exact ⟨E', by convert hE' using 1; push_cast; ring⟩
  choose e he using hall
  have hex : ∀ s : ℂ, ∃ k : ℕ, Y₀ - k * Real.log 2 < s.re := fun s => by
    obtain ⟨k, hk⟩ := exists_nat_gt ((Y₀ - s.re) / Real.log 2)
    exact ⟨k, by rw [div_lt_iff₀ hlog2] at hk; linarith⟩
  choose κ hκ using hex
  -- the family does not depend on the half strip
  have heq : ∀ (k j : ℕ) (s : ℂ), s ∈ halfStrip a b (Y₀ - k * Real.log 2) → e (κ s) j s = e k j s := fun k j s hs => (he (κ s)).unique ha hab hb (he k) j ⟨hκ s, hs.2⟩ hs
  have hd : ∀ j, DifferentiableOn ℂ (fun s => e (κ s) j s) {s | a < s.im ∧ s.im < b} := fun j s hs => by
    have hmem : s ∈ halfStrip a b (Y₀ - κ s * Real.log 2) := ⟨hκ s, hs⟩
    have h1 := (he (κ s) j).1.differentiableAt ((isOpen_halfStrip _ _ _).mem_nhds hmem)
    exact (h1.congr_of_eventuallyEq (by filter_upwards [(isOpen_halfStrip _ _ _).mem_nhds hmem] with y hy using heq _ j y hy)).differentiableWithinAt
  have htop : ∀ j s, a < s.im → s.im < b → green_function c 0 < (exp s).re → e (κ s) j s = rayF c (2 ^ j * θ) s := fun j s h1 h2 h3 => (he (κ s) j).2.1 s ⟨hκ s, h1, h2⟩ h3
  refine ⟨fun j s => e (κ s) j s, fun j => ⟨hd j, htop j, fun s h1 h2 => (he (κ s) j).2.2 s ⟨hκ s, h1, h2⟩, fun s h1 h2 => ?_⟩⟩
  -- the functional equation, by the identity theorem
  have hSo : IsOpen {s : ℂ | a < s.im ∧ s.im < b} := (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  have hSc : IsPreconnected {s : ℂ | a < s.im ∧ s.im < b} := ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  obtain ⟨p, hp, hpt⟩ := exists_top ha hab hb (green_function c 0) 0
  have hL : DifferentiableOn ℂ (fun s => fc c (e (κ s) j s)) {s : ℂ | a < s.im ∧ s.im < b} := (by simpa using differentiable_iterate_fc c 1 : Differentiable ℂ (fc c)).comp_differentiableOn (hd j)
  have hR : DifferentiableOn ℂ (fun s => e (κ (s + (Real.log 2 : ℝ))) (j + 1) (s + (Real.log 2 : ℝ))) {s : ℂ | a < s.im ∧ s.im < b} := (hd (j + 1)).comp (by fun_prop) fun s hs => by show a < (s + (Real.log 2 : ℝ)).im ∧ (s + (Real.log 2 : ℝ)).im < b; rw [im_shift]; exact hs
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hL.analyticOnNhd hSo) (hR.analyticOnNhd hSo) hSc (show p ∈ {s : ℂ | a < s.im ∧ s.im < b} from hp.2) ?_ (show s ∈ {s : ℂ | a < s.im ∧ s.im < b} from ⟨h1, h2⟩)
  filter_upwards [hSo.mem_nhds (show p ∈ {s : ℂ | a < s.im ∧ s.im < b} from hp.2), (isOpen_lt continuous_const hexp).mem_nhds hpt] with y hy hyt
  have hyt : green_function c 0 < (exp y).re := hyt
  rw [htop j y hy.1 hy.2 hyt, fc_rayF hyt, htop (j + 1) _ (by rw [im_shift]; exact hy.1) (by rw [im_shift]; exact hy.2) (by rw [exp_add_log_two]; simp; linarith), pow_succ', mul_assoc]

end sector

/-! ## The inequality -/

/-- A limit of logarithms, for smaller and smaller losses at the sides. -/
lemma exists_log_of_inner {a b C : ℝ} {lam : ℂ} (hab : a < b) (h : ∀ a' b', a < a' → a' < b' → b' < b → ∃ w : ℂ, exp w = lam ∧ (b' - a') * ‖w‖ ^ 2 ≤ C) : ∃ w : ℂ, exp w = lam ∧ (b - a) * ‖w‖ ^ 2 ≤ C := by
  set δ := b - a with hδ
  have hδ0 : 0 < δ := sub_pos.2 hab
  have h3 : ∀ k : ℕ, 0 < δ / (k + 3) ∧ δ / (k + 3) ≤ δ / 3 := fun k => ⟨by positivity, by gcongr; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩
  choose w hw1 hw2 using fun k : ℕ => h (a + δ / (k + 3)) (b - δ / (k + 3)) (by linarith [(h3 k).1]) (by linarith [(h3 k).2]) (by linarith [(h3 k).1])
  have hbd : ∀ k, w k ∈ closedBall (0 : ℂ) (max 1 (3 * C / δ)) := fun k => by
    rw [mem_closedBall_zero_iff]
    have h4 : δ / 3 * ‖w k‖ ^ 2 ≤ C := le_trans (by gcongr; linarith [(h3 k).2]) (hw2 k)
    have h5 : ‖w k‖ ^ 2 ≤ 3 * C / δ := by rw [le_div_iff₀ hδ0]; linarith
    rcases le_total ‖w k‖ 1 with h6 | h6
    · exact h6.trans (le_max_left _ _)
    · exact (by nlinarith : ‖w k‖ ≤ 3 * C / δ).trans (le_max_right _ _)
  obtain ⟨v, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) _).tendsto_subseq hbd
  refine ⟨v, tendsto_nhds_unique ((Complex.continuous_exp.tendsto v).comp hlim) (tendsto_const_nhds.congr fun k => (hw1 _).symm), ?_⟩
  have h7 : Tendsto (fun k : ℕ => δ / ((φ k : ℝ) + 3)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
  have h8 : Tendsto (fun k => (b - δ / ((φ k : ℝ) + 3) - (a + δ / ((φ k : ℝ) + 3))) * ‖w (φ k)‖ ^ 2) atTop (𝓝 ((b - 0 - (a + 0)) * ‖v‖ ^ 2)) :=
    ((tendsto_const_nhds.sub h7).sub (tendsto_const_nhds.add h7)).mul (hlim.norm.pow 2)
  have h9 := le_of_tendsto h8 (Eventually.of_forall fun k => hw2 _)
  rwa [sub_zero, add_zero] at h9

section main
variable {a b : ℝ} {E : ℕ → ℂ → ℂ}

/-- The facts on the extended sector that are used below. -/
structure Sector (c : ℂ) (θ a b : ℝ) (E : ℕ → ℂ → ℂ) : Prop where
  diff : ∀ j, DifferentiableOn ℂ (E j) {s | a < s.im ∧ s.im < b}
  top : ∀ j s, a < s.im → s.im < b → green_function c 0 < (exp s).re → E j s = rayF c (2 ^ j * θ) s
  green : ∀ j s, a < s.im → s.im < b → green_function c (E j s) = (exp s).re
  step : ∀ j s, a < s.im → s.im < b → fc c (E j s) = E (j + 1) (s + (Real.log 2 : ℝ))
  ne : ∀ j s, a < s.im → s.im < b → E j s ≠ 0

namespace Sector

variable (S : Sector c θ a b E)
include S

lemma iterate (k j : ℕ) {s : ℂ} (h1 : a < s.im) (h2 : s.im < b) : (fc c)^[k] (E j s) = E (j + k) (s + ((k * Real.log 2 : ℝ) : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, S.step _ _ (by rw [im_shift]; exact h1) (by rw [im_shift]; exact h2)]
    congr 1; push_cast; ring

omit S in
lemma re_exp_pos (ha : -(π / 2) < a) (hb : b < π / 2) {y : ℂ} (h1 : a < y.im) (h2 : y.im < b) : 0 < (exp y).re := by
  rw [Complex.exp_re]; exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- The way up: `exp` grows by `r`. -/
def _root_.MLC.Quadratic.up (y : ℂ) (r : ℝ) : ℂ := log (exp y + r)

omit S in
lemma up_facts (ha : -(π / 2) < a) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (hb : b < π / 2) {y : ℂ} (h1 : a < y.im) (h2 : y.im < b) :
    up y 0 = y ∧ (∀ r : ℝ, 0 ≤ r → exp (up y r) = exp y + r) ∧ (∀ r : ℝ, 0 ≤ r → a < (up y r).im ∧ (up y r).im < b) ∧ ContinuousOn (up y) (Ici 0) := by
  have hpi := Real.pi_pos
  have hx := re_exp_pos ha hb h1 h2
  have hre : ∀ r : ℝ, (exp y + (r : ℂ)).re = (exp y).re + r := fun r => by rw [add_re, ofReal_re]
  have him : ∀ r : ℝ, (exp y + (r : ℂ)).im = (exp y).im := fun r => by rw [add_im, ofReal_im, add_zero]
  have hne : ∀ r : ℝ, 0 ≤ r → exp y + (r : ℂ) ≠ 0 := fun r hr h0 => by
    have := congrArg Complex.re h0; rw [hre, zero_re] at this; linarith
  have hP0 : up y 0 = y := by
    unfold up; rw [ofReal_zero, add_zero, Complex.log_exp (by linarith) (by linarith)]
  refine ⟨hP0, fun r hr => Complex.exp_log (hne r hr), fun r hr => ?_, ContinuousOn.clog (by fun_prop) fun r hr => Or.inl (by rw [hre]; linarith [mem_Ici.1 hr])⟩
  have harg : ∀ r : ℝ, 0 ≤ r → (up y r).im = Real.arctan ((exp y).im / ((exp y).re + r)) := fun r hr => by
    have h3 : 0 < (exp y + (r : ℂ)).re := by rw [hre]; linarith
    have h4 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h3)
    unfold up
    rw [Complex.log_im, ← Real.arctan_tan (abs_lt.1 h4).1 (abs_lt.1 h4).2, Complex.tan_arg, hre, him]
  have h0 : y.im = Real.arctan ((exp y).im / ((exp y).re + 0)) := by rw [← harg 0 le_rfl, hP0]
  rw [harg r hr]
  rcases le_total 0 (exp y).im with h | h
  · have h3 : (exp y).im / ((exp y).re + r) ≤ (exp y).im / ((exp y).re + 0) := div_le_div_of_nonneg_left h (by linarith) (by linarith)
    have h4 := Real.arctan_strictMono.monotone h3
    have h5 : 0 ≤ Real.arctan ((exp y).im / ((exp y).re + r)) := Real.arctan_nonneg.2 (div_nonneg h (by linarith))
    refine ⟨?_, by linarith⟩
    rcases ha0.lt_or_eq with h6 | h6
    · linarith
    · rcases h.lt_or_eq with h7 | h7
      · rw [h6]; exact Real.arctan_pos.2 (div_pos h7 (by linarith))
      · rw [← h7, zero_div, Real.arctan_zero] at h0; linarith
  · have h3 : (exp y).im / ((exp y).re + 0) ≤ (exp y).im / ((exp y).re + r) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have h4 := Real.arctan_strictMono.monotone h3
    have h5 : Real.arctan ((exp y).im / ((exp y).re + r)) ≤ 0 := Real.arctan_le_zero.2 (div_nonpos_of_nonpos_of_nonneg h (by linarith))
    refine ⟨by linarith, ?_⟩
    rcases hb0.lt_or_eq with h6 | h6
    · linarith
    · rcases h.lt_or_eq with h7 | h7
      · rw [← h6]; exact Real.arctan_lt_zero.2 (div_neg_of_neg_of_pos h7 (by linarith))
      · rw [h7, zero_div, Real.arctan_zero] at h0; linarith

/-- Along the way up, after `k` steps the orbit is in the exterior coordinate. -/
lemma value_up (ha : -(π / 2) < a) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (hb : b < π / 2) {k : ℕ} {y : ℂ} (h1 : a < y.im) (h2 : y.im < b) (hk : green_function c 0 < 2 ^ k * (exp y).re) {r : ℝ} (hr : 0 ≤ r) :
    (fc c)^[k] (E 0 (up y r)) = psiU c (exp (((2 * π * (2 ^ k * θ) : ℝ) : ℂ) * I + 2 ^ k * (exp y + r))) := by
  obtain ⟨-, u2, u3, -⟩ := up_facts ha ha0 hb0 hb h1 h2
  obtain ⟨q1, q2⟩ := u3 r hr
  have hexpk : exp (up y r + ((k * Real.log 2 : ℝ) : ℂ)) = 2 ^ k * (exp y + r) := by
    rw [Complex.exp_add, u2 r hr, ← ofReal_exp, ← Real.log_pow, Real.exp_log (by positivity)]; push_cast; ring
  have h2k : ((2 : ℂ) ^ k) = ((2 ^ k : ℝ) : ℂ) := by push_cast; rfl
  have habove : green_function c 0 < (exp (up y r + ((k * Real.log 2 : ℝ) : ℂ))).re := by
    rw [hexpk, h2k, re_ofReal_mul, add_re, ofReal_re]
    exact hk.trans_le (by gcongr; linarith)
  rw [S.iterate k 0 q1 q2, S.top _ _ (by rw [im_shift]; exact q1) (by rw [im_shift]; exact q2) habove]
  unfold rayF
  rw [hexpk, zero_add]

/-- **The extended sector is one-to-one**, as long as the angles differ by less than one turn. -/
theorem inj (hc0 : 0 < green_function c 0) (ha : -(π / 2) < a) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (hb : b < π / 2) {u v : ℂ} (hu : a < u.im ∧ u.im < b) (hv : a < v.im ∧ v.im < b) (he : E 0 u = E 0 v)
    (hlt : |(exp u).im - (exp v).im| < 2 * π) : u = v := by
  have hpi := Real.pi_pos
  have hxu := re_exp_pos ha hb hu.1 hu.2
  have hxv := re_exp_pos ha hb hv.1 hv.2
  obtain ⟨u1, u2, u3, u4⟩ := up_facts ha ha0 hb0 hb hu.1 hu.2
  obtain ⟨v1, v2, v3, v4⟩ := up_facts ha ha0 hb0 hb hv.1 hv.2
  -- a time after which both are above the critical level
  obtain ⟨k, hk⟩ : ∃ k : ℕ, green_function c 0 < 2 ^ k * min (exp u).re (exp v).re := by
    have h0 : 0 < min (exp u).re (exp v).re := lt_min hxu hxv
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (green_function c 0 / min (exp u).re (exp v).re) (one_lt_two (α := ℝ))
    exact ⟨k, by rwa [div_lt_iff₀ h0] at hk⟩
  have h2k0 : (0 : ℝ) ≤ 2 ^ k := by positivity
  have hku : green_function c 0 < 2 ^ k * (exp u).re := hk.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) h2k0)
  have hkv : green_function c 0 < 2 ^ k * (exp v).re := hk.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) h2k0)
  have hOm : ∀ y : ℂ, green_function c 0 < 2 ^ k * (exp y).re → exp (((2 * π * (2 ^ k * θ) : ℝ) : ℂ) * I + 2 ^ k * (exp y + ((0 : ℝ) : ℂ))) ∈ Omc c := fun y hy => by
    refine exp_mem_Omc ?_
    have e1 : (((2 * π * (2 ^ k * θ) : ℝ) : ℂ) * I + 2 ^ k * (exp y + ((0 : ℝ) : ℂ))).re = 2 ^ k * (exp y).re := by
      rw [ray_arg_re, show ((2 : ℂ) ^ k) = ((2 ^ k : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, ofReal_zero, add_zero]
    rw [e1]; exact hy
  -- the images under `f^k` agree on the whole way
  have e0 : (fc c)^[k] (E 0 (up u 0)) = (fc c)^[k] (E 0 (up v 0)) := by rw [u1, v1, he]
  rw [S.value_up ha ha0 hb0 hb hu.1 hu.2 hku le_rfl, S.value_up ha ha0 hb0 hb hv.1 hv.2 hkv le_rfl] at e0
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (psiU_injOn (hOm u hku) (hOm v hkv) e0)
  have hag : ∀ r ∈ Ici (0 : ℝ), (fc c)^[k] (E 0 (up u r)) = (fc c)^[k] (E 0 (up v r)) := fun r hr => by
    rw [S.value_up ha ha0 hb0 hb hu.1 hu.2 hku hr, S.value_up ha ha0 hb0 hb hv.1 hv.2 hkv hr]
    refine congrArg (psiU c) (Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩)
    rw [ofReal_zero] at hm
    linear_combination hm
  have hcu : ContinuousOn (fun r => E 0 (up u r)) (Ici 0) := (S.diff 0).continuousOn.comp u4 fun r hr => u3 r hr
  have hcv : ContinuousOn (fun r => E 0 (up v r)) (Ici 0) := (S.diff 0).continuousOn.comp v4 fun r hr => v3 r hr
  have hnz : ∀ r ∈ Ici (0 : ℝ), ∀ j < k, (fc c)^[j] (E 0 (up v r)) ≠ 0 := fun r hr j _ => by
    obtain ⟨q1, q2⟩ := v3 r hr
    rw [S.iterate j 0 q1 q2]; exact S.ne _ _ (by rw [im_shift]; exact q1) (by rw [im_shift]; exact q2)
  have hstart : E 0 (up u 0) = E 0 (up v 0) := by rw [u1, v1, he]
  have hall := eqOn_of_iterate_eq (c := c) (isPreconnected_Ici (a := (0 : ℝ))) k hcu hcv hag hnz (mem_Ici.2 le_rfl) hstart
  -- far up the exterior coordinate decides
  have hR : (0 : ℝ) ≤ green_function c 0 := hc0.le
  have h5 : E 0 (up u (green_function c 0)) = E 0 (up v (green_function c 0)) := hall (mem_Ici.2 hR)
  have t1 : green_function c 0 < (exp (up u (green_function c 0))).re := by rw [u2 _ hR, add_re, ofReal_re]; linarith
  have t2 : green_function c 0 < (exp (up v (green_function c 0))).re := by rw [v2 _ hR, add_re, ofReal_re]; linarith
  rw [S.top 0 _ (u3 _ hR).1 (u3 _ hR).2 t1, S.top 0 _ (v3 _ hR).1 (v3 _ hR).2 t2] at h5
  obtain ⟨m', hm'⟩ := rayF_inj t1 t2 h5
  rw [u2 _ hR, v2 _ hR, sub_self, zero_add] at hm'
  have h6 : exp u = exp v + ((2 * π * m' : ℝ) : ℂ) * I := by push_cast; linear_combination hm'
  have h7 : (exp u).im - (exp v).im = 2 * π * m' := by rw [h6]; simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have h8 : m' = 0 := by
    rw [h7, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hlt
    have h9 : |(m' : ℝ)| < 1 := by by_contra h; push Not at h; nlinarith
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h9)
  rw [h8] at h6
  have h9 : exp u = exp v := by simpa using h6
  rw [← Complex.log_exp (x := u) (by linarith [hu.1]) (by linarith [hu.2]), h9, Complex.log_exp (by linarith [hv.1]) (by linarith [hv.2])]

end Sector

/-- The sector of `exists_sector` in this form. -/
theorem exists_sector' (hM : c ∉ MandelbrotSet) (ha : -(π / 2) < a) (hab : a < b) (hb : b < π / 2) {x : ℝ} (hx : dynRay c x (Real.exp (green_function c c)) = c)
    (H : ∀ s : ℂ, a < s.im → s.im < b → ∀ j : ℕ, 1 ≤ j → ∀ m : ℤ, exp s ≠ green_function c c + 2 * π * I * (x - 2 ^ j * θ + m)) : ∃ E, Sector c θ a b E := by
  have hG0 : 0 < green_function c 0 := green_zero_pos hM
  have hGc := green_value c
  obtain ⟨E, hE⟩ := exists_sector hM ha hab hb hx H
  refine ⟨E, fun j => (hE j).1, fun j => (hE j).2.1, fun j => (hE j).2.2.1, fun j => (hE j).2.2.2, fun j s h1 h2 h0 => ?_⟩
  -- a zero gives the critical value one step later
  have h3 := (hE j).2.2.2 s h1 h2
  rw [h0, show fc c 0 = c by simp [fc_eq]] at h3
  have k1 : a < (s + (Real.log 2 : ℝ)).im := by rw [im_shift]; exact h1
  have k2 : (s + (Real.log 2 : ℝ)).im < b := by rw [im_shift]; exact h2
  have h4 := (hE (j + 1)).2.2.1 _ k1 k2
  rw [← h3] at h4
  have h5 : green_function c 0 < (exp (s + (Real.log 2 : ℝ))).re := by rw [← h4, hGc]; linarith
  rw [(hE (j + 1)).2.1 _ k1 k2 h5, rayF_eq_dynRay, ← h4] at h3
  have h6 : dynRay c (2 ^ (j + 1) * θ + (exp (s + (Real.log 2 : ℝ))).im / (2 * π)) (Real.exp (green_function c c)) = dynRay c x (Real.exp (green_function c c)) := h3.symm.trans hx.symm
  have hEx : Real.exp (green_function c 0) < Real.exp (green_function c c) := Real.exp_lt_exp.2 (by rw [hGc]; linarith)
  obtain ⟨-, m, hm⟩ := (paraRayPt_eq_iff (Real.exp_pos _) (Real.exp_pos _)).1 (psiU_injOn (paraRayPt_mem_Omc hEx) (paraRayPt_mem_Omc hEx) h6)
  refine H _ k1 k2 (j + 1) (by omega) m ?_
  have h7 : ((green_function c c : ℂ) + 2 * π * I * (x - 2 ^ (j + 1) * θ + m)) = (green_function c c : ℂ) + ((2 * π * (x - 2 ^ (j + 1) * θ + m) : ℝ) : ℂ) * I := by push_cast; ring
  have h8 : (exp (s + (Real.log 2 : ℝ))).im = 2 * π * (x - 2 ^ (j + 1) * θ + m) := by
    have hpi := Real.pi_pos
    field_simp at hm
    linarith
  rw [h7]
  apply Complex.ext
  · rw [← h4]; simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring
  · rw [h8]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re]; ring

set_option maxHeartbeats 1000000 in
/-- **The inequality for a sector next to a periodic ray, for `c ∉ M`.** The sector lands at a periodic point `z`, and its multiplier satisfies the inequality of the strip of width `b - a`. -/
theorem broken_ray_inequality (hM : c ∉ MandelbrotSet) {n : ℕ} (hn : 1 ≤ n) (hper : ∃ l : ℤ, (2 : ℝ) ^ n * θ = θ + l) (ha : -(π / 2) < a) (ha0 : a ≤ 0) (hab : a < b) (hb0 : 0 ≤ b) (hb : b < π / 2) {x : ℝ}
    (hx : dynRay c x (Real.exp (green_function c c)) = c)
    (H : ∀ s : ℂ, a < s.im → s.im < b → ∀ j : ℕ, 1 ≤ j → ∀ m : ℤ, exp s ≠ green_function c c + 2 * π * I * (x - 2 ^ j * θ + m)) :
    ∃ (e : ℂ → ℂ) (z w : ℂ), (∀ s, a < s.im → s.im < b → green_function c 0 < (exp s).re → e s = rayF c θ s) ∧ DifferentiableOn ℂ e {s | a < s.im ∧ s.im < b} ∧
      (∀ s, a < s.im → s.im < b → (fc c)^[n] (e s) = e (s + ((n * Real.log 2 : ℝ) : ℂ))) ∧ (∀ t, a < t → t < b → Tendsto (fun r : ℝ => e (r + t * I)) atBot (𝓝 z)) ∧
      (fc c)^[n] z = z ∧ exp w = deriv ((fc c)^[n]) z ∧ 0 < w.re ∧ (b - a) * ‖w‖ ^ 2 ≤ 2 * π * (n * Real.log 2) * w.re := by
  have hG0 : 0 < green_function c 0 := green_zero_pos hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi := Real.pi_pos
  obtain ⟨E, S⟩ := exists_sector' hM ha hab hb hx H
  have hSo : IsOpen {s : ℂ | a < s.im ∧ s.im < b} := (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
  have hSc : IsPreconnected {s : ℂ | a < s.im ∧ s.im < b} := ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
  have hexp : Continuous fun x : ℂ => (exp x).re := continuous_re.comp Complex.continuous_exp
  -- the family is periodic
  obtain ⟨l, hl⟩ := hper
  have hEn : ∀ s, a < s.im → s.im < b → E n s = E 0 s := fun s h1 h2 => by
    obtain ⟨p, hp, hpt⟩ := exists_top ha hab hb (green_function c 0) 0
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ((S.diff n).analyticOnNhd hSo) ((S.diff 0).analyticOnNhd hSo) hSc (show p ∈ {s : ℂ | a < s.im ∧ s.im < b} from hp.2) ?_ (show s ∈ {s : ℂ | a < s.im ∧ s.im < b} from ⟨h1, h2⟩)
    filter_upwards [hSo.mem_nhds (show p ∈ {s : ℂ | a < s.im ∧ s.im < b} from hp.2), (isOpen_lt continuous_const hexp).mem_nhds hpt] with y hy hyt
    rw [S.top n y hy.1 hy.2 hyt, S.top 0 y hy.1 hy.2 hyt, hl, rayF_congr_int, pow_zero, one_mul]
  set T : ℝ := n * Real.log 2 with hT
  have hT0 : 0 < T := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                         positivity
  have hstep : ∀ s, a < s.im → s.im < b → (fc c)^[n] (E 0 s) = E 0 (s + (T : ℂ)) := fun s h1 h2 => by
    rw [S.iterate n 0 h1 h2, zero_add, hEn _ (by rw [im_shift]; exact h1) (by rw [im_shift]; exact h2)]
  have hcos : ∀ y : ℂ, a < y.im → y.im < b → 0 < (exp y).re := fun y h1 h2 => by
    rw [Complex.exp_re]; exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hF : Differentiable ℂ ((fc c)^[n]) := differentiable_iterate_fc c n
  have hle : ∀ y : ℂ, (exp y).re ≤ Real.exp y.re := fun y => (Complex.re_le_norm _).trans_eq (Complex.norm_exp y)
  -- the landing point
  obtain ⟨z, hz, hland⟩ := exists_landing_of_strip hF (fun z hz => repelling_of_not_mem_M hM hn hz) (K := {z | green_function c z = 0}) (E := E 0) (B := max (48 * (1 + ‖c‖)) (Real.exp (Real.exp 1) + 1)) hT0 hab (S.diff 0) hstep
    (fun s h1 h2 h3 => norm_le_of_green_le c (by rw [S.green 0 s h1 h2]; exact (hle s).trans (Real.exp_le_exp.2 h3.le)))
    (fun s h1 h2 h0 => by have h0 : green_function c (E 0 s) = 0 := h0; rw [S.green 0 s h1 h2] at h0; exact (hcos s h1 h2).ne' h0)
    (fun s h1 h2 φ v hφ hv => by
      have him : ∀ k : ℕ, (s - φ k * (T : ℂ)).im = s.im := fun k => by simp
      have hre : ∀ k : ℕ, (s - φ k * (T : ℂ)).re = s.re - φ k * T := fun k => by simp
      have e1 := ((continuous_green_function c).tendsto v).comp hv
      refine tendsto_nhds_unique e1 (squeeze_zero (fun k => green_function_nonneg c _) (fun k => ?_) (g := fun k => Real.exp (s.re - φ k * T)) ?_)
      · show green_function c (E 0 _) ≤ _
        rw [S.green 0 _ (by rw [him]; exact h1) (by rw [him]; exact h2), ← hre]; exact hle _
      · refine Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp ?_))
        exact (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_mul_const hT0)
  have hrep := repelling_of_not_mem_M hM hn hz
  have hd0 : deriv ((fc c)^[n]) z ≠ 0 := norm_pos_iff.1 (one_pos.trans hrep)
  set L := log (deriv ((fc c)^[n]) z) with hL
  have hLe : exp L = deriv ((fc c)^[n]) z := Complex.exp_log hd0
  have hLre : 0 < L.re := by rw [hL, Complex.log_re]; exact Real.log_pos hrep
  have hGz : green_function c z = 0 := by
    have h1 := PuzzleBase.green_iterate (c := c) n z
    rw [hz] at h1
    have h2 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
    exact (mul_eq_zero.1 (by linarith : (2 ^ n - 1) * green_function c z = 0)).resolve_left (by linarith)
  -- a level below which the angles are small
  set μ := min (Real.cos a) (Real.cos b) with hμ
  have hμ0 : 0 < μ := lt_min (Real.cos_pos_of_mem_Ioo ⟨ha, by linarith⟩) (Real.cos_pos_of_mem_Ioo ⟨by linarith, hb⟩)
  have hμc : ∀ t, a < t → t < b → μ ≤ Real.cos t := fun t h1 h2 => by
    rcases le_total 0 t with h5 | h5
    · exact (min_le_right _ _).trans (Real.cos_le_cos_of_nonneg_of_le_pi h5 (by linarith) h2.le)
    · refine (min_le_left _ _).trans ?_
      rw [← Real.cos_neg a, ← Real.cos_neg t]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  set X := Real.log (μ) with hX
  have hsmall : ∀ y : ℂ, a < y.im → y.im < b → (exp y).re < μ → |(exp y).im| < 1 := fun y h1 h2 h3 => by
    rw [Complex.exp_re] at h3
    have h4 := hμc _ h1 h2
    have h5 : Real.exp y.re < 1 := by
      by_contra h; push Not at h
      nlinarith [Real.exp_pos y.re]
    exact ((Complex.abs_im_le_norm _).trans_eq (Complex.norm_exp y)).trans_lt h5
  have key := exists_log_of_inner (a := a) (b := b) (C := 2 * π * T * L.re) (lam := deriv ((fc c)^[n]) z) hab fun a' b' ha' hab' hb' => by
    obtain ⟨w, hw1, hw2⟩ := strip_inequality (F := (fc c)^[n]) hF hz hLe hLre (m := 1) (E := E 0) (X := X) hT0 hab' ((S.diff 0).mono fun s hs => ⟨ha'.trans hs.2.1, hs.2.2.trans hb'⟩)
      (fun s _ h1 h2 h0 => (hcos s (ha'.trans h1) (h2.trans hb')).ne' (by rw [← S.green 0 s (ha'.trans h1) (h2.trans hb'), h0, hGz]))
      (fun V hV => by
        obtain ⟨Y, hY⟩ := hland a' b' ha' hb' V hV
        exact ⟨Y, fun s h1 h2 h3 => hY s h1 h2.le h3.le⟩)
      (fun s _ h1 h2 => by
        have him : (s - (T : ℂ)).im = s.im := by simp
        rw [Function.iterate_one, hstep _ (by rw [him]; exact ha'.trans h1) (by rw [him]; exact h2.trans hb'), sub_add_cancel])
      (fun s s' h1 h2 h3 h1' h2' h3' h4 j hj => by
        have k1 := ha'.trans h2; have k2 := h3.trans hb'; have k1' := ha'.trans h2'; have k2' := h3'.trans hb'
        -- `j` steps on the right side
        have him : ∀ i : ℕ, (s' + ((i * T : ℝ) : ℂ)).im = s'.im := fun i => im_shift _ _
        have hit : ∀ i : ℕ, ((fc c)^[n])^[i] (E 0 s') = E 0 (s' + ((i * T : ℝ) : ℂ)) := fun i => by
          induction i with
          | zero => simp
          | succ i ih =>
            rw [Function.iterate_succ_apply', ih, hstep _ (by rw [him]; exact k1') (by rw [him]; exact k2')]
            congr 1; push_cast; ring
        rw [hit j] at hj
        have hG1 := S.green 0 s k1 k2
        have hG2 := S.green 0 (s' + ((j * T : ℝ) : ℂ)) (by rw [him]; exact k1') (by rw [him]; exact k2')
        rw [hj, hG1] at hG2
        have hsm : (exp s).re < μ := (hle s).trans_lt (by rw [← Real.exp_log hμ0]; exact Real.exp_lt_exp.2 h1)
        have q1 := hsmall s k1 k2 hsm
        have q2 := hsmall (s' + ((j * T : ℝ) : ℂ)) (by rw [him]; exact k1') (by rw [him]; exact k2') (by rw [← hG2]; exact hsm)
        have h5 := S.inj hG0 ha ha0 hb0 hb ⟨k1, k2⟩ (v := s' + ((j * T : ℝ) : ℂ)) ⟨by rw [him]; exact k1', by rw [him]; exact k2'⟩ hj.symm (by
          obtain ⟨o1, o2⟩ := abs_lt.1 q1
          obtain ⟨o3, o4⟩ := abs_lt.1 q2
          rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three])
        have h6 : s.re - s'.re = j * T := by rw [h5, re_shift]; ring
        rw [h6, abs_of_nonneg (by positivity)] at h4
        have h7 : (j : ℝ) < 1 := by by_contra h; push Not at h; nlinarith
        have h8 : j = 0 := by have : j < 1 := by exact_mod_cast h7
                              omega
        rw [h5, h8, Nat.cast_zero, zero_mul, ofReal_zero, add_zero])
    exact ⟨w, by rw [hw1, Nat.cast_one, one_mul, hLe], hw2⟩
  obtain ⟨w, hw1, hw2⟩ := key
  have hwre : w.re = L.re := by
    have h1 : Real.exp w.re = Real.exp L.re := by rw [← Complex.norm_exp, ← Complex.norm_exp, hw1, hLe]
    exact Real.exp_injective h1
  refine ⟨E 0, z, w, fun s h1 h2 h3 => by rw [S.top 0 s h1 h2 h3, pow_zero, one_mul], S.diff 0, hstep, fun t h1 h2 => ?_, hz, hw1, by rw [hwre]; exact hLre, by rw [hwre]; exact hw2⟩
  rw [tendsto_def]
  intro V hV
  obtain ⟨Y, hY⟩ := hland t t h1 h2 V hV
  filter_upwards [Iio_mem_atBot Y] with r hr
  exact hY _ (by simpa using hr) (by simp) (by simp)

/-- **The one-sided inequality** (Levin). Let `c ∉ M` with the external angle `x`, let `2^n θ = θ` modulo 1, and let no `x - 2^j θ`, `j ≥ 1`, be in `(0, g)` modulo 1. Then the ray `θ` is not broken on the side of the larger angles,
in a sector of the opening `β = arctan (2π g / G(c))`; it lands on this side at a point `z` with `f_c^n(z) = z`, and `(f_c^n)'(z) = e^w` with `β |w|² ≤ 2π n log 2 · Re w`. -/
theorem one_sided_inequality (hM : c ∉ MandelbrotSet) {n : ℕ} (hn : 1 ≤ n) (hper : ∃ l : ℤ, (2 : ℝ) ^ n * θ = θ + l) {x g : ℝ} (hx : dynRay c x (Real.exp (green_function c c)) = c) (hg : 0 < g)
    (hgap : ∀ j : ℕ, 1 ≤ j → ∀ m : ℤ, ¬ (0 < x - 2 ^ j * θ + m ∧ x - 2 ^ j * θ + m < g)) :
    ∃ (e : ℂ → ℂ) (z w : ℂ), (∀ s, 0 < s.im → s.im < Real.arctan (2 * π * g / green_function c c) → green_function c 0 < (exp s).re → e s = rayF c θ s) ∧
      (∀ t, 0 < t → t < Real.arctan (2 * π * g / green_function c c) → Tendsto (fun r : ℝ => e (r + t * I)) atBot (𝓝 z)) ∧
      (fc c)^[n] z = z ∧ exp w = deriv ((fc c)^[n]) z ∧ 0 < w.re ∧ Real.arctan (2 * π * g / green_function c c) * ‖w‖ ^ 2 ≤ 2 * π * (n * Real.log 2) * w.re := by
  have hpi := Real.pi_pos
  have hG0 : 0 < green_function c 0 := green_zero_pos hM
  have hGc : 0 < green_function c c := by rw [green_value]; linarith
  have hβ : 0 < Real.arctan (2 * π * g / green_function c c) := Real.arctan_pos.2 (by positivity)
  have H : ∀ s : ℂ, 0 < s.im → s.im < Real.arctan (2 * π * g / green_function c c) → ∀ j : ℕ, 1 ≤ j → ∀ m : ℤ, exp s ≠ green_function c c + 2 * π * I * (x - 2 ^ j * θ + m) := by
    intro s h1 h2 j hj m he
    refine hgap j hj m ?_
    have h7 : ((green_function c c : ℂ) + 2 * π * I * (x - 2 ^ j * θ + m)) = (green_function c c : ℂ) + ((2 * π * (x - 2 ^ j * θ + m) : ℝ) : ℂ) * I := by push_cast; ring
    rw [h7] at he
    have hre : (exp s).re = green_function c c := by rw [he]; simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]; ring
    have him : (exp s).im = 2 * π * (x - 2 ^ j * θ + m) := by rw [he]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re]; ring
    have hb2 := Real.arctan_lt_pi_div_two (2 * π * g / green_function c c)
    have hcos : 0 < Real.cos s.im := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsin : 0 < Real.sin s.im := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
    rw [Complex.exp_re] at hre
    rw [Complex.exp_im] at him
    have htan : Real.tan s.im < 2 * π * g / green_function c c := by
      rw [← Real.tan_arctan (2 * π * g / green_function c c)]
      exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) hb2 h2
    rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcos hGc, ← hre] at htan
    have h8 : 0 < 2 * π * (x - 2 ^ j * θ + m) := by rw [← him]; exact mul_pos (Real.exp_pos _) hsin
    have h9 : 2 * π * (x - 2 ^ j * θ + m) < 2 * π * g := by
      rw [← him]
      have h10 : Real.exp s.re * Real.sin s.im * Real.cos s.im < 2 * π * g * Real.cos s.im := by nlinarith
      exact lt_of_mul_lt_mul_right h10 hcos.le
    exact ⟨pos_of_mul_pos_right h8 (by positivity), lt_of_mul_lt_mul_left h9 (by positivity)⟩
  obtain ⟨e, z, w, h1, -, -, h2, h3, h4, h5, h6⟩ := broken_ray_inequality hM hn hper (a := 0) (b := Real.arctan (2 * π * g / green_function c c)) (by linarith) le_rfl hβ hβ.le (Real.arctan_lt_pi_div_two _) hx H
  exact ⟨e, z, w, h1, h2, h3, h4, h5, by rwa [sub_zero] at h6⟩

end main

end

end MLC.Quadratic
