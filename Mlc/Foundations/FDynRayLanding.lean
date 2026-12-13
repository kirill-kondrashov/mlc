import Mlc.Foundations.FDynLandingStable
import Mlc.Foundations.FDynRays
import Mlc.Foundations.FDynLandingType
import Mlc.Foundations.FRiemInverse

/-!
# The canonical inverse Böttcher coordinate lands rational rays; the dichotomy for parameter rays

For `c ∈ M` the canonical inverse Böttcher coordinate `ψ_c = psiU c` of `FDynRayContinuity` is an
inverse Böttcher coordinate in the sense of `FDynRays` (`isInvBottcher_psiU`: holomorphic, injective,
`G_c(ψ_c w) = log |w|`, `ψ_c(w²) = f_c(ψ_c w)`, `ψ_c(w)/w → 1`, onto `ℂ ∖ K_c`; `psiU_sq` holds for
every `c`). Hence the landing theorems of `FDynRays` apply to the rays `γ_c(ϑ, s) = ψ_c(s e^{2πiϑ})`
(`extRay_eq_dynRay`): `dynRay_lands_periodic` — a periodic ray of `f_c`, `c ∈ M`, lands at a fixed
point `z` of `f_c^p` with `|(f_c^p)'(z)| ≥ 1`.

Combined with the stability of landing (`FDynLandingStable`) this gives
`iterate_eq_or_indifferent`: if `c₀` is an accumulation point of the parameter ray `R_θ`,
`2^{k+p}θ ≡ 2^kθ`, then either `f_{c₀}^{k+p}(c₀) = f_{c₀}^k(c₀)` (a Misiurewicz parameter), or the
periodic ray of angle `2^kθ` of `f_{c₀}` lands at a fixed point of `f_{c₀}^p` with multiplier of
modulus exactly `1`. The second alternative is the one that needs Fatou's theory of parabolic points.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

section Bridge

variable {c : ℂ}

/-- The functional equation of the inverse Böttcher coordinate: `ψ_c(w²) = f_c(ψ_c(w))`. -/
theorem psiU_sq {w : ℂ} (hw : w ∈ Omc c) : psiU c (w ^ 2) = fc c (psiU c w) := by
  obtain ⟨hz, hΦ⟩ := psiU_mem hw
  have hfz : fc c (psiU c w) ∈ Uc c := by
    have := orbit_mem_Uc hz 1
    simpa [orbit_succ] using this
  have h1 : bottcherU c (LogChoice c) (fc c (psiU c w)) = w ^ 2 := by
    rw [bottcherU_fc (goodLog_choice c).1 hz, hΦ]
  rw [← h1]
  exact psiC_bottcherU' (goodLog_choice c) hfz

theorem psiU_injOn : InjOn (psiU c) (Omc c) := by
  intro w hw w' hw' h
  rw [← (psiU_mem hw).2, ← (psiU_mem hw').2, h]

/-- For `c ∈ M`, `ψ_c` is an inverse Böttcher coordinate in the sense of `FDynRays`. -/
theorem isInvBottcher_psiU (hc : c ∈ MandelbrotSet) : IsInvBottcher c (psiU c) := by
  have hOm : Omc c = {w : ℂ | 1 < ‖w‖} := Omc_eq_of_mem hc
  have hUc : Uc c = (K c)ᶜ := Uc_eq_compl_K hc
  have hgood := goodLog_choice c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : DifferentiableOn ℂ (bottcherU c (LogChoice c)) (Uc c) :=
      bottcherU_differentiableOn hgood.1.eq_log hgood.1.diff
    have h := MLC.Foundations.Riem.differentiableOn_invFunOn (isOpen_Uc c) hd hgood.2.1
    have himg : bottcherU c (LogChoice c) '' Uc c = Omc c :=
      Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact bottcherU_mem_Omc hgood.1 hz) hgood.2.2
    rw [himg, hOm] at h
    exact h
  · intro w hw
    have := (psiU_mem (c := c) (by rw [hOm]; exact hw)).1
    rw [hUc] at this
    exact this
  · intro w hw
    obtain ⟨hz, hΦ⟩ := psiU_mem (c := c) (by rw [hOm]; exact hw)
    have h1 := log_norm_bottcherU hgood.1 hz
    rw [hΦ] at h1
    exact h1.symm
  · intro w hw
    exact psiU_sq (by rw [hOm]; exact hw)
  · intro w hw w' hw' h
    exact psiU_injOn (by rw [hOm]; exact hw) (by rw [hOm]; exact hw') h
  · intro ε hε
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (farRadius c)).bddAbove_image
      (continuous_green_function c).continuousOn
    refine ⟨max (Real.exp B + 1) (3 * ‖c‖ / ε + 1), fun w hw => ?_⟩
    have hw1 : Real.exp B + 1 < ‖w‖ := lt_of_le_of_lt (le_max_left _ _) hw
    have hw2 : 3 * ‖c‖ / ε + 1 < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) hw
    have hwpos : 1 < ‖w‖ := by linarith [Real.exp_pos B]
    have hwO : w ∈ Omc c := by rw [hOm]; exact hwpos
    obtain ⟨hz, hΦ⟩ := psiU_mem hwO
    have hG : green_function c (psiU c w) = Real.log ‖w‖ := by
      have h1 := log_norm_bottcherU hgood.1 hz
      rw [hΦ] at h1
      exact h1.symm
    have hfar : farRadius c < ‖psiU c w‖ := by
      by_contra hle
      have hmem : psiU c w ∈ closedBall (0 : ℂ) (farRadius c) := by
        rw [mem_closedBall, dist_zero_right]; exact not_lt.1 hle
      have h1 : green_function c (psiU c w) ≤ B := hB ⟨_, hmem, rfl⟩
      have h2 : B < Real.log ‖w‖ := (Real.lt_log_iff_exp_lt (by linarith)).2 (by linarith)
      linarith
    have hz1 : 1 ≤ ‖psiU c w‖ := by
      have := le_max_left (48 * (1 + ‖c‖)) (Real.exp (green_function c 0) + 1)
      have h3 : 48 * (1 + ‖c‖) ≤ farRadius c := le_max_left _ _
      nlinarith [norm_nonneg c]
    have hbw : bottcherU c (LogChoice c) (psiU c w) = bottcher c (psiU c w) :=
      bottcherU_eq_bottcher hgood.1.eq_log hfar
    have hd := norm_bottcher_sub_le (c := c) (far_subset_dom hfar)
    rw [← hbw, hΦ] at hd
    have hw0 : 0 < ‖w‖ := by linarith
    have hwne : w ≠ 0 := norm_pos_iff.1 hw0
    have heq : psiU c w / w - 1 = (psiU c w - w) / w := by field_simp
    rw [heq, norm_div, div_lt_iff₀ hw0]
    have h4 : ‖psiU c w - w‖ = ‖w - psiU c w‖ := norm_sub_rev _ _
    have h5 : 3 * ‖c‖ / ‖psiU c w‖ ≤ 3 * ‖c‖ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg c]
    have h6 : 3 * ‖c‖ < ε * ‖w‖ := by
      have := (div_lt_iff₀ hε).1 (by linarith : 3 * ‖c‖ / ε < ‖w‖)
      linarith
    linarith
  · intro z hz
    have hzU : z ∈ Uc c := by rw [hUc]; exact hz
    refine ⟨bottcherU c (LogChoice c) z, ?_, psiC_bottcherU' hgood hzU⟩
    have := bottcherU_mem_Omc hgood.1 hzU
    rw [hOm] at this
    exact this

end Bridge

section Landing

lemma extRay_eq_dynRay (c : ℂ) (ϑ s : ℝ) : extRay (psiU c) ϑ s = dynRay c ϑ (Real.exp s) := by
  unfold extRay dynRay paraRayPt
  congr 1
  rw [Complex.ofReal_exp, add_comm, Complex.exp_add]

/-- The dynamical ray `γ_c(ϑ, ·)` as `s → 1⁺` is `extRay (ψ_c) ϑ` as `s → 0⁺`. -/
lemma tendsto_dynRay_of_extRay {c : ℂ} {ϑ : ℝ} {z : ℂ}
    (h : Tendsto (extRay (psiU c) ϑ) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun s : ℝ => dynRay c ϑ s) (𝓝[>] 1) (𝓝 z) := by
  have hlog : Tendsto Real.log (𝓝[>] (1 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Real.continuousAt_log (one_ne_zero)).tendsto
      rw [Real.log_one] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using Real.log_pos hs
  refine (h.comp hlog).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := lt_trans one_pos hs
  simp only [Function.comp_apply]
  rw [extRay_eq_dynRay, Real.exp_log hs0]

/-- **Periodic dynamical rays land** (for `c ∈ M`), at a fixed point of `f_c^p` that is not attracting. -/
theorem dynRay_lands_periodic {c : ℂ} (hc : c ∈ MandelbrotSet) {ϑ : ℝ} {p : ℕ} (hp : 1 ≤ p)
    {m : ℤ} (hm : (2 : ℝ) ^ p * ϑ = ϑ + m) :
    ∃ z, Tendsto (fun s : ℝ => dynRay c ϑ s) (𝓝[>] 1) (𝓝 z) ∧ (fc c)^[p] z = z ∧
      1 ≤ ‖deriv ((fc c)^[p]) z‖ := by
  have h := isInvBottcher_psiU hc
  obtain ⟨z, hz, hfix⟩ := h.extRay_lands_periodic ϑ hp hm
  exact ⟨z, tendsto_dynRay_of_extRay hz, hfix, h.landing_not_attracting hp hm hz⟩

/-- **Landing of preperiodic parameter rays, up to an indifferent landing point.** If `c₀` is an
accumulation point of the parameter ray `R_θ`, `2^{k+p}θ ≡ 2^kθ`, then either `c₀` is a Misiurewicz
parameter `f_{c₀}^{k+p}(c₀) = f_{c₀}^k(c₀)`, or the periodic ray of angle `2^kθ` of `f_{c₀}` lands at a
fixed point `z` of `f_{c₀}^p` with multiplier of modulus exactly `1`. -/
theorem iterate_eq_or_indifferent {θ : ℝ} {k p : ℕ} (hp : 1 ≤ p) {m : ℤ}
    (hm : (2 : ℝ) ^ (k + p) * θ = 2 ^ k * θ + m) {c0 : ℂ} (hc0 : c0 ∈ rayAccum θ) :
    (fc c0)^[k + p] c0 = (fc c0)^[k] c0 ∨
      ∃ z, Tendsto (fun s : ℝ => dynRay c0 (2 ^ k * θ) s) (𝓝[>] 1) (𝓝 z) ∧
        (fc c0)^[p] z = z ∧ ‖deriv ((fc c0)^[p]) z‖ = 1 := by
  have hcM : c0 ∈ MandelbrotSet := rayAccum_subset_mandelbrot θ hc0
  have hm' : (2 : ℝ) ^ p * (2 ^ k * θ) = 2 ^ k * θ + m := by rw [← hm]; ring
  obtain ⟨z, hland, hfix, hge⟩ := dynRay_lands_periodic hcM hp hm'
  rcases hge.lt_or_eq with hlt | heq
  · exact Or.inl (iterate_eq_of_accum hp hm hc0 hland hlt)
  · exact Or.inr ⟨z, hland, hfix, heq.symm⟩

end Landing

end

end MLC.Quadratic
