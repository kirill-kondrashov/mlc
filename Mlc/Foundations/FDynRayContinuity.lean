import Mlc.Foundations.FDynBottcherUc
import Mlc.Foundations.FDynBottcherGlobal
import Mlc.Foundations.FDynGreenUniform
import Mlc.Foundations.FDynPhiMOutside
import Mlc.Foundations.FWindBasic

/-!
# Dynamical rays depend continuously on the parameter, across the boundary of `M`

For every `c` (inside or outside the Mandelbrot set) let `U_c = {G_c > G_c(0)}`; for `c ∈ M` this is
the basin of infinity `ℂ ∖ K_c`, for `c ∉ M` it is the region on which the Böttcher coordinate
`Φ_c : U_c → {|w| > exp G_c(0)}` is an isomorphism. This file proves that the inverse
`ψ_c(w) = Φ_c⁻¹(w)` is **jointly continuous in `(c, w)`** on `{|w| > exp G_c(0)}`, and hence that the
dynamical ray `γ_c(ξ, s) = ψ_c(s e^{2πiξ})` is continuous in `(c, ξ, s)` (`continuousOn_dynRay`).

The proof has three layers.

* **The logarithm `ℓ_c` of `1 + c/z²` is jointly continuous on `W = {(c, z) : z ∈ U_c}`**
  (`continuousOn_ellJoint`). Locally `ℓ_c(z) = ℓ_c(z₀) + Log (g(c,z)/g(c,z₀))`
  (`local_log`, uniqueness of continuous logarithms on a ball); the set of `z ∈ U_{c₀}` at which
  `c ↦ ℓ_c(z)` is continuous at `c₀` is open, closed in the connected set `U_{c₀}`, and contains
  the points beyond `farRadius` (`continuousAt_slice`).
* **`Φ_c(z)` is jointly continuous on `W`** (`continuousOn_phiJoint`): it equals
  `z · exp (Epart c ℓ_c z n)` for any `n` with `f_cⁿ z` beyond `farRadius c`, and `Epart` is a finite
  sum of `ℓ_c (f_c^j z)` plus the series of `FDynBottcher`.
* **`ψ_c(w)` is jointly continuous** (`continuousOn_psiJoint`) by a closed-graph argument: `ψ` is
  locally bounded (`G_c(ψ_c(w)) = log |w|`), and a cluster value `z` of `ψ_{c}(w)` as `(c,w) → (c₀,w₀)`
  satisfies `G_{c₀}(z) = log |w₀|` and `Φ_{c₀}(z) = w₀`, so `z = ψ_{c₀}(w₀)` by injectivity.

To treat all `c` uniformly, a *good logarithm* (`GoodLog`) is one whose coordinate `Φ_c` is a bijection
`U_c → Ω_c`; it exists for every `c` (`exists_goodLog`: from `FDynBottcherUc` for `c ∉ M`, and from
`FDynBottcherGlobal` for `c ∈ M`, where the two coordinates agree). The logarithm principal near `∞`
is unique (`IsBottcherLogU.eqOn`), so `ψ_c` is canonical (`psiU`). Also proved: `G_c(γ_c(ξ,s)) = log s`
(`green_dynRay`), the functional equation `f_c(γ_c(ξ,s)) = γ_c(2ξ, s²)` (`fc_dynRay`), and the unified
dictionary `dynRay_paraRay`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

section Unified

lemma Uc_eq_compl_K {c : ℂ} (hc : c ∈ MandelbrotSet) : Uc c = (K c)ᶜ := by
  have h0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).mpr (zero_mem_K hc)
  ext z
  show green_function c 0 < green_function c z ↔ z ∉ K c
  rw [h0]; exact green_function_pos_iff_not_mem_K c z

lemma isConnected_Uc' (c : ℂ) : IsConnected (Uc c) := by
  by_cases hc : c ∈ MandelbrotSet
  · rw [Uc_eq_compl_K hc]; exact isConnected_compl_K c
  · exact isConnected_Uc hc

lemma Omc_eq_of_mem {c : ℂ} (hc : c ∈ MandelbrotSet) : Omc c = {w : ℂ | 1 < ‖w‖} := by
  have h0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).mpr (zero_mem_K hc)
  ext w; simp [Omc, h0]

lemma IsBottcherLog.toU {c : ℂ} {ℓ : ℂ → ℂ} (hc : c ∈ MandelbrotSet) (h : IsBottcherLog c ℓ) :
    IsBottcherLogU c ℓ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Uc_eq_compl_K hc]; exact h.diff
  · rw [Uc_eq_compl_K hc]; exact h.exp_eq
  · intro z hz; exact h.eq_log z (far_subset_dom hz)

lemma bottcherU_eq_global {c : ℂ} {ℓ : ℂ → ℂ} (hc : c ∈ MandelbrotSet) (h : IsBottcherLog c ℓ)
    {z : ℂ} (hz : z ∉ K c) : bottcherU c ℓ z = bottcherGlobal c ℓ z := by
  obtain ⟨n, hn⟩ := exists_orbit_beyond_far hz
  unfold bottcherU bottcherGlobal
  rw [LamF_eq (h.toU hc).eq_log hn, Lam_eq h.eq_log (far_subset_dom hn)]

/-- A logarithm of `1 + c/z²` on `U_c` whose Böttcher coordinate is a bijection `U_c → Ω_c`. -/
def GoodLog (c : ℂ) (ℓ : ℂ → ℂ) : Prop :=
  IsBottcherLogU c ℓ ∧ Set.InjOn (bottcherU c ℓ) (Uc c) ∧ Set.SurjOn (bottcherU c ℓ) (Uc c) (Omc c)

theorem exists_goodLog (c : ℂ) : ∃ ℓ, GoodLog c ℓ := by
  by_cases hc : c ∈ MandelbrotSet
  · obtain ⟨ℓ, h⟩ := exists_isBottcherLog hc
    refine ⟨ℓ, h.toU hc, ?_, ?_⟩
    · rw [Uc_eq_compl_K hc]
      exact (bottcherGlobal_injOn hc h).congr (fun z hz => (bottcherU_eq_global hc h hz).symm)
    · rw [Uc_eq_compl_K hc, Omc_eq_of_mem hc]
      exact (bottcherGlobal_surjOn hc h).congr (fun z hz => (bottcherU_eq_global hc h hz).symm)
  · obtain ⟨ℓ, h⟩ := exists_isBottcherLogU hc
    exact ⟨ℓ, h, bottcherU_injOn hc h, bottcherU_surjOn hc h⟩

lemma psiC_mem' {c : ℂ} {ℓ : ℂ → ℂ} (h : GoodLog c ℓ) {w : ℂ} (hw : w ∈ Omc c) :
    psiC c ℓ w ∈ Uc c ∧ bottcherU c ℓ (psiC c ℓ w) = w := by
  obtain ⟨z, hz, rfl⟩ := h.2.2 hw
  exact ⟨Function.invFunOn_mem (f := bottcherU c ℓ) (s := Uc c) ⟨z, hz, rfl⟩,
    Function.invFunOn_eq (f := bottcherU c ℓ) (s := Uc c) ⟨z, hz, rfl⟩⟩

end Unified

section LogCont

/-- The function whose logarithm `ℓ` is: `g(c, z) = 1 + c / z²`. -/
def gg (c z : ℂ) : ℂ := 1 + c / z ^ 2

lemma continuousAt_gg {c0 z0 : ℂ} (hz : z0 ≠ 0) :
    ContinuousAt (fun q : ℂ × ℂ => gg q.1 q.2) (c0, z0) := by
  unfold gg
  have h2 : ContinuousAt (fun q : ℂ × ℂ => q.2 ^ 2) (c0, z0) := (continuous_snd.pow 2).continuousAt
  have h3 : ContinuousAt (fun q : ℂ × ℂ => q.1 / q.2 ^ 2) (c0, z0) :=
    ContinuousAt.div (f := fun q : ℂ × ℂ => q.1) (g := fun q : ℂ × ℂ => q.2 ^ 2)
      continuousAt_fst h2 (pow_ne_zero 2 hz)
  exact continuousAt_const.add h3

lemma continuousAt_ratio {c0 z0 : ℂ} (hz : z0 ≠ 0) (hg : gg c0 z0 ≠ 0) :
    ContinuousAt (fun q : ℂ × ℂ => gg q.1 q.2 / gg q.1 z0) (c0, z0) := by
  have h1 := continuousAt_gg (c0 := c0) hz
  have hq : ContinuousAt (fun q : ℂ × ℂ => (q.1, z0)) (c0, z0) :=
    continuousAt_fst.prodMk continuousAt_const
  have h2 : ContinuousAt (fun q : ℂ × ℂ => gg q.1 z0) (c0, z0) :=
    ContinuousAt.comp (g := fun q : ℂ × ℂ => gg q.1 q.2) (f := fun q : ℂ × ℂ => (q.1, z0))
      (continuousAt_gg hz) hq
  simp only [div_eq_mul_inv]
  exact h1.mul (h2.inv₀ hg)

lemma isOpen_W : IsOpen {q : ℂ × ℂ | q.2 ∈ Uc q.1} :=
  isOpen_lt (continuous_green_joint.comp (continuous_fst.prodMk continuous_const))
    (continuous_green_joint.comp (continuous_fst.prodMk continuous_snd))

lemma continuous_farRadius : Continuous farRadius := by
  unfold farRadius
  exact (continuous_const.mul (continuous_const.add continuous_norm)).max
    ((Real.continuous_exp.comp (continuous_green_joint.comp
      (continuous_id.prodMk continuous_const))).add continuous_const)

variable {L : ℂ → ℂ → ℂ}

/-- Near `(c₀, z₀)` the logarithm `ℓ_c` differs from `ℓ_c(z₀)` by the principal logarithm of the
ratio `g(c,z)/g(c,z₀)`. -/
lemma local_log (hL : ∀ c, IsBottcherLogU c (L c)) {c0 z0 : ℂ} (h : z0 ∈ Uc c0) :
    ∃ ε > 0, ∀ c z, dist c c0 < ε → dist z z0 < ε →
      z ∈ Uc c ∧ gg c z / gg c z0 ∈ slitPlane ∧ L c z = L c z0 + Complex.log (gg c z / gg c z0) := by
  have hz0 : z0 ≠ 0 := ne_zero_of_mem_Uc h
  have hg0 : gg c0 z0 ≠ 0 := one_add_div_sq_ne_zero_of_mem_Uc h
  have hW : ∀ᶠ q : ℂ × ℂ in 𝓝 (c0, z0), q.2 ∈ Uc q.1 := isOpen_W.mem_nhds h
  have hR : ∀ᶠ q : ℂ × ℂ in 𝓝 (c0, z0), gg q.1 q.2 / gg q.1 z0 ∈ slitPlane := by
    refine (continuousAt_ratio hz0 hg0).eventually_mem (isOpen_slitPlane.mem_nhds ?_)
    simp [div_self hg0]
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 (hW.and hR)
  have hεq : ∀ c z, dist c c0 < ε → dist z z0 < ε →
      z ∈ Uc c ∧ gg c z / gg c z0 ∈ slitPlane := fun c z hc hz =>
    hεP (y := (c, z)) (by rw [Prod.dist_eq]; exact max_lt hc hz)
  refine ⟨ε, hε, fun c z hc hz => ⟨(hεq c z hc hz).1, (hεq c z hc hz).2, ?_⟩⟩
  have hball : ∀ w ∈ ball z0 ε, w ∈ Uc c ∧ gg c w / gg c z0 ∈ slitPlane := fun w hw =>
    hεq c w hc (mem_ball.1 hw)
  have : PreconnectedSpace (ball z0 ε) := Subtype.preconnectedSpace (convex_ball z0 ε).isPreconnected
  have hc1 : Continuous (fun w : ball z0 ε => L c w - L c z0) := by
    have h0 : ContinuousOn (L c) (ball z0 ε) :=
      (hL c).diff.continuousOn.mono fun w hw => (hball w hw).1
    have h1 : Continuous (fun w : ball z0 ε => L c w) := h0.domRestrict
    exact Continuous.sub (f := fun w : ball z0 ε => L c w) (g := fun _ => L c z0) h1 continuous_const
  have hc2 : Continuous (fun w : ball z0 ε => Complex.log (gg c w / gg c z0)) := by
    have : ContinuousOn (fun w => Complex.log (gg c w / gg c z0)) (ball z0 ε) := by
      intro w hw
      have hw0 : w ≠ 0 := ne_zero_of_mem_Uc (hball w hw).1
      have hq : ContinuousAt (fun w : ℂ => (c, w)) w := continuousAt_const.prodMk continuousAt_id
      have hg : ContinuousAt (fun w : ℂ => gg c w) w :=
        ContinuousAt.comp (g := fun q : ℂ × ℂ => gg q.1 q.2) (f := fun w : ℂ => (c, w))
          (continuousAt_gg hw0) hq
      have hr : ContinuousAt (fun w : ℂ => gg c w / gg c z0) w := by
        simp only [div_eq_mul_inv]
        exact hg.mul continuousAt_const
      exact ContinuousAt.continuousWithinAt
        (ContinuousAt.comp (g := Complex.log) (continuousAt_clog (hball w hw).2) hr)
    exact this.domRestrict
  have hexp : ∀ w : ball z0 ε, Complex.exp (L c w - L c z0) =
      Complex.exp (Complex.log (gg c w / gg c z0)) := by
    intro w
    rw [Complex.exp_log (slitPlane_ne_zero (hball w w.2).2), Complex.exp_sub,
      (hL c).exp_eq w (hball w w.2).1, (hL c).exp_eq z0 (hball z0 (mem_ball_self hε)).1]
    rfl
  obtain ⟨n, hn⟩ := MLC.Foundations.Wind.continuous_log_unique hc1 hc2 hexp
  have h00 := hn ⟨z0, mem_ball_self hε⟩
  have hgz : gg c z0 ≠ 0 :=
    one_add_div_sq_ne_zero_of_mem_Uc (hball z0 (mem_ball_self hε)).1
  simp only [sub_self, div_self hgz, Complex.log_one, zero_add] at h00
  have hn0 : (n : ℂ) = 0 := by
    have : (n : ℂ) * (2 * π * I) = 0 := h00.symm
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have := hn ⟨z, mem_ball.2 hz⟩
  simp only [hn0, zero_mul, add_zero] at this
  linear_combination this

end LogCont

section LogCont2

variable {L : ℂ → ℂ → ℂ}

lemma continuousAt_gg_fst {c0 z : ℂ} (hz : z ≠ 0) : ContinuousAt (fun c : ℂ => gg c z) c0 := by
  have hq : ContinuousAt (fun c : ℂ => (c, z)) c0 := continuousAt_id.prodMk continuousAt_const
  exact ContinuousAt.comp (g := fun q : ℂ × ℂ => gg q.1 q.2) (f := fun c : ℂ => (c, z))
    (continuousAt_gg hz) hq

/-- The correction term `Log (g(c,z)/g(c,z₀))` is continuous in `c`. -/
lemma continuousAt_logratio {c0 z z0 : ℂ} (hz : z ≠ 0) (hz0 : z0 ≠ 0) (hg0 : gg c0 z0 ≠ 0)
    (hs : gg c0 z / gg c0 z0 ∈ slitPlane) :
    ContinuousAt (fun c : ℂ => Complex.log (gg c z / gg c z0)) c0 := by
  have h1 := continuousAt_gg_fst (c0 := c0) hz
  have h2 := continuousAt_gg_fst (c0 := c0) hz0
  have hr : ContinuousAt (fun c : ℂ => gg c z / gg c z0) c0 := by
    simp only [div_eq_mul_inv]
    exact h1.mul (h2.inv₀ hg0)
  exact ContinuousAt.comp (g := Complex.log) (continuousAt_clog hs) hr

/-- Far away, `ℓ_c z = Log (1 + c/z²)` is continuous in `c`. -/
lemma continuousAt_far (hL : ∀ c, IsBottcherLogU c (L c)) (c0 : ℂ) :
    ∃ z1 ∈ Uc c0, ContinuousAt (fun c => L c z1) c0 := by
  set r : ℝ := farRadius c0 + 1 with hr
  have hr0 : 0 < r := by have := farRadius_nonneg c0; linarith
  have hnorm : ‖(r : ℂ)‖ = r := by simp [Complex.norm_real, abs_of_pos hr0]
  refine ⟨(r : ℂ), far_subset_Uc (by rw [hnorm, hr]; linarith), ?_⟩
  have hz1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hev : ∀ᶠ c in 𝓝 c0, farRadius c < ‖(r : ℂ)‖ := by
    have : ContinuousAt farRadius c0 := continuous_farRadius.continuousAt
    refine this.eventually (Iio_mem_nhds ?_)
    rw [hnorm, hr]; linarith
  have hslit : gg c0 (r : ℂ) ∈ slitPlane := by
    have hfar : 48 * (1 + ‖c0‖) < r := by
      have : 48 * (1 + ‖c0‖) ≤ farRadius c0 := le_max_left _ _
      linarith
    have h1 : ‖c0 / (r : ℂ) ^ 2‖ < 1 := by
      rw [norm_div, norm_pow, hnorm]
      have hc : 0 ≤ ‖c0‖ := norm_nonneg c0
      rw [div_lt_one (by positivity)]
      nlinarith
    rw [mem_slitPlane_iff]
    left
    have : |(c0 / (r : ℂ) ^ 2).re| ≤ ‖c0 / (r : ℂ) ^ 2‖ := Complex.abs_re_le_norm _
    have h3 := abs_le.1 this
    show 0 < (1 + c0 / (r : ℂ) ^ 2).re
    rw [Complex.add_re, Complex.one_re]
    linarith [h3.1]
  have hcont : ContinuousAt (fun c : ℂ => Complex.log (gg c (r : ℂ))) c0 :=
    ContinuousAt.comp (g := Complex.log) (continuousAt_clog hslit)
      (continuousAt_gg_fst (c0 := c0) hz1)
  refine hcont.congr ?_
  filter_upwards [hev] with c hc
  exact ((hL c).eq_log _ hc).symm

end LogCont2

section LogCont3

variable {L : ℂ → ℂ → ℂ}

/-- For fixed `z₀ ∈ U_{c₀}`, `c ↦ ℓ_c(z₀)` is continuous at `c₀` (connectedness of `U_{c₀}`). -/
lemma continuousAt_slice (hL : ∀ c, IsBottcherLogU c (L c)) (c0 : ℂ) :
    ∀ z0 ∈ Uc c0, ContinuousAt (fun c => L c z0) c0 := by
  set S : Set ℂ := {z | z ∈ Uc c0 ∧ ContinuousAt (fun c => L c z) c0} with hS
  have transfer : ∀ z0 ∈ Uc c0, ∃ ε > 0, ∀ z ∈ ball z0 ε, z ∈ Uc c0 ∧
      (ContinuousAt (fun c => L c z) c0 ↔ ContinuousAt (fun c => L c z0) c0) := by
    intro z0 hz0U
    obtain ⟨ε, hε, hloc⟩ := local_log hL hz0U
    refine ⟨ε, hε, fun z hz => ?_⟩
    have hzd : dist z z0 < ε := mem_ball.1 hz
    obtain ⟨hzU, hslit, -⟩ := hloc c0 z (by simpa using hε) hzd
    have hz0' : z ≠ 0 := ne_zero_of_mem_Uc hzU
    have hz00 : z0 ≠ 0 := ne_zero_of_mem_Uc hz0U
    have hg0 : gg c0 z0 ≠ 0 := one_add_div_sq_ne_zero_of_mem_Uc hz0U
    have hQ := continuousAt_logratio hz0' hz00 hg0 hslit
    have hev : ∀ᶠ c in 𝓝 c0, L c z = L c z0 + Complex.log (gg c z / gg c z0) := by
      filter_upwards [Metric.ball_mem_nhds c0 hε] with c hc
      exact (hloc c z (mem_ball.1 hc) hzd).2.2
    refine ⟨hzU, ⟨fun h => ?_, fun h => ?_⟩⟩
    · refine (h.sub hQ).congr ?_
      filter_upwards [hev] with c hc
      show L c z - _ = L c z0
      rw [hc]; ring
    · refine (h.add hQ).congr ?_
      filter_upwards [hev] with c hc
      exact hc.symm
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hzc⟩
    obtain ⟨ε, hε, ht⟩ := transfer z hzU
    filter_upwards [ball_mem_nhds z hε] with w hw
    exact ⟨(ht w hw).1, (ht w hw).2.2 hzc⟩
  obtain ⟨z1, hz1U, hz1c⟩ := continuousAt_far hL c0
  have hsub : Uc c0 ⊆ S := by
    refine (isConnected_Uc' c0).isPreconnected.subset_of_closure_inter_subset hopen
      ⟨z1, hz1U, ⟨hz1U, hz1c⟩⟩ ?_
    rintro z ⟨hzcl, hzU⟩
    obtain ⟨ε, hε, ht⟩ := transfer z hzU
    obtain ⟨b, hbS, hb⟩ := Metric.mem_closure_iff.1 hzcl ε hε
    have hbb : b ∈ ball z ε := by rw [mem_ball, dist_comm]; exact hb
    exact ⟨hzU, (ht b hbb).2.1 hbS.2⟩
  intro z0 hz0
  exact (hsub hz0).2

/-- **The logarithm `ℓ_c(z)` of `1 + c/z²` is jointly continuous in `(c, z)`** on
`W = {(c, z) : G_c(z) > G_c(0)}`. -/
theorem continuousOn_ellJoint (hL : ∀ c, IsBottcherLogU c (L c)) :
    ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2) {q : ℂ × ℂ | q.2 ∈ Uc q.1} := by
  rintro ⟨c0, z0⟩ (h : z0 ∈ Uc c0)
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨ε, hε, hloc⟩ := local_log hL h
  have hz0 : z0 ≠ 0 := ne_zero_of_mem_Uc h
  have hg0 : gg c0 z0 ≠ 0 := one_add_div_sq_ne_zero_of_mem_Uc h
  have h1 : ContinuousAt (fun q : ℂ × ℂ => L q.1 z0) (c0, z0) :=
    ContinuousAt.comp (g := fun c => L c z0) (f := Prod.fst) (continuousAt_slice hL c0 z0 h)
      continuousAt_fst
  have hone : gg c0 z0 / gg c0 z0 ∈ slitPlane := by rw [div_self hg0]; exact one_mem_slitPlane
  have h2 : ContinuousAt (fun q : ℂ × ℂ => Complex.log (gg q.1 q.2 / gg q.1 z0)) (c0, z0) :=
    ContinuousAt.comp (g := Complex.log) (continuousAt_clog hone) (continuousAt_ratio hz0 hg0)
  refine (h1.add h2).congr ?_
  filter_upwards [ball_mem_nhds (c0, z0) hε] with q hq
  rw [mem_ball, Prod.dist_eq] at hq
  exact (hloc q.1 q.2 (lt_of_le_of_lt (le_max_left _ _) hq)
    (lt_of_le_of_lt (le_max_right _ _) hq)).2.2.symm

end LogCont3

section PhiCont

variable {L : ℂ → ℂ → ℂ}

/-- **The Böttcher coordinate `Φ_c(z)` is jointly continuous in `(c, z)`** on
`W = {(c, z) : G_c(z) > G_c(0)}`, across the boundary of the Mandelbrot set. -/
theorem continuousOn_phiJoint (hL : ∀ c, IsBottcherLogU c (L c)) :
    ContinuousOn (fun q : ℂ × ℂ => bottcherU q.1 (L q.1) q.2) {q : ℂ × ℂ | q.2 ∈ Uc q.1} := by
  rintro ⟨c0, z0⟩ (h : z0 ∈ Uc c0)
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨n, hn⟩ := exists_orbit_beyond_far (Uc_notMem_K h)
  have hopen : IsOpen {q : ℂ × ℂ | farRadius q.1 < ‖orbit q.1 q.2 n‖} :=
    isOpen_lt (continuous_farRadius.comp continuous_fst)
      (continuous_norm.comp (continuous_orbit_joint n))
  have hform : (fun q : ℂ × ℂ => bottcherU q.1 (L q.1) q.2) =ᶠ[𝓝 (c0, z0)]
      fun q => q.2 * Complex.exp (Epart q.1 (L q.1) q.2 n) := by
    filter_upwards [hopen.mem_nhds hn] with q hq
    unfold bottcherU
    rw [LamF_eq (hL q.1).eq_log hq]
  refine ContinuousAt.congr ?_ hform.symm
  have hterm : ∀ j : ℕ, ContinuousAt (fun q : ℂ × ℂ => L q.1 (orbit q.1 q.2 j)) (c0, z0) := by
    intro j
    have hq : ContinuousAt (fun q : ℂ × ℂ => (q.1, orbit q.1 q.2 j)) (c0, z0) :=
      continuousAt_fst.prodMk (continuous_orbit_joint j).continuousAt
    have hj : ContinuousAt (fun q : ℂ × ℂ => L q.1 q.2) (c0, orbit c0 z0 j) :=
      (continuousOn_ellJoint hL).continuousAt (isOpen_W.mem_nhds (orbit_mem_Uc h j))
    exact ContinuousAt.comp (g := fun q : ℂ × ℂ => L q.1 q.2)
      (f := fun q : ℂ × ℂ => (q.1, orbit q.1 q.2 j)) hj hq
  have htail : ContinuousAt (fun q : ℂ × ℂ => bottcherExp q.1 (orbit q.1 q.2 n)) (c0, z0) := by
    have hq : ContinuousAt (fun q : ℂ × ℂ => (q.1, orbit q.1 q.2 n)) (c0, z0) :=
      continuousAt_fst.prodMk (continuous_orbit_joint n).continuousAt
    have hj : ContinuousAt (fun q : ℂ × ℂ => bottcherExp q.1 q.2) (c0, orbit c0 z0 n) :=
      continuousOn_bottcherExp_joint.continuousAt
        (isOpen_bottcherDom_joint.mem_nhds (far_subset_dom hn))
    exact ContinuousAt.comp (g := fun q : ℂ × ℂ => bottcherExp q.1 q.2)
      (f := fun q : ℂ × ℂ => (q.1, orbit q.1 q.2 n)) hj hq
  have hE : ContinuousAt (fun q : ℂ × ℂ => Epart q.1 (L q.1) q.2 n) (c0, z0) := by
    unfold Epart
    have hsum : ContinuousAt (fun q : ℂ × ℂ =>
        ∑ j ∈ Finset.range n, (1 / 2 : ℂ) ^ (j + 1) * L q.1 (orbit q.1 q.2 j)) (c0, z0) :=
      tendsto_finsetSum _ fun j _ => continuousAt_const.mul (hterm j)
    exact hsum.add (continuousAt_const.mul htail)
  exact continuousAt_snd.mul hE.cexp

end PhiCont

section PsiCont

/-- The exterior `{(c, w) : |w| > exp G_c(0)}` of the parameter-dependent disc; for `c ∈ M` it is
`{|w| > 1}` and for `c ∉ M` it is the image of `U_c` under `Φ_c`. -/
def Dom : Set (ℂ × ℂ) := {p | Real.exp (green_function p.1 0) < ‖p.2‖}

lemma continuous_green_zero : Continuous (fun c : ℂ => green_function c 0) :=
  Continuous.comp (g := fun p : ℂ × ℂ => green_function p.1 p.2) (f := fun c : ℂ => (c, (0 : ℂ)))
    continuous_green_joint (continuous_id.prodMk continuous_const)

lemma isOpen_Dom : IsOpen Dom := by
  have h1 : Continuous (fun p : ℂ × ℂ => green_function p.1 0) :=
    continuous_green_zero.comp continuous_fst
  have h2 : Continuous (fun p : ℂ × ℂ => Real.exp (green_function p.1 0)) :=
    Real.continuous_exp.comp h1
  have h3 : Continuous (fun p : ℂ × ℂ => ‖p.2‖) := continuous_norm.comp continuous_snd
  exact isOpen_lt h2 h3

/-- If `F(p, f p) = 0` for `p` near `p₀`, `F` is continuous at `(p₀, z)` and `z` is a cluster
value of `f` at `p₀`, then `F(p₀, z) = 0`. -/
lemma eq_zero_of_mapClusterPt {α β E : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace E] [T2Space E]
    {F : α × β → E} {f : α → β} {p0 : α} {z : β} (hF : ContinuousAt F (p0, z))
    (hcl : MapClusterPt z (𝓝 p0) f) {e : E} (h0 : ∀ᶠ p in 𝓝 p0, F (p, f p) = e) :
    F (p0, z) = e := by
  by_contra hne
  have hev : ∀ᶠ q in 𝓝 (p0, z), F q ≠ e := hF.eventually_ne hne
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hev
  have hfreq : ∃ᶠ p in 𝓝 p0, f p ∈ V := mapClusterPt_iff_frequently.1 hcl V hV
  have hUev : ∀ᶠ p in 𝓝 p0, p ∈ U := hU
  obtain ⟨p, hpV, hpU, hp0⟩ := (hfreq.and_eventually (hUev.and h0)).exists
  exact hUV (mk_mem_prod hpU hpV) hp0

variable {L : ℂ → ℂ → ℂ}

/-- **The inverse Böttcher coordinate `ψ_c(w)` is jointly continuous in `(c, w)`** on
`{|w| > exp G_c(0)}`, across the boundary of the Mandelbrot set. -/
theorem continuousOn_psiJoint (hL : ∀ c, GoodLog c (L c)) :
    ContinuousOn (fun p : ℂ × ℂ => psiC p.1 (L p.1) p.2) Dom := by
  rintro ⟨c0, w0⟩ (hp0 : Real.exp (green_function c0 0) < ‖w0‖)
  refine ContinuousAt.continuousWithinAt ?_
  set ψ : ℂ × ℂ → ℂ := fun p => psiC p.1 (L p.1) p.2 with hψ
  have hDom : Dom ∈ 𝓝 (c0, w0) := isOpen_Dom.mem_nhds hp0
  have hw0pos : 0 < ‖w0‖ := lt_trans (Real.exp_pos _) hp0
  have hw0 : w0 ≠ 0 := norm_pos_iff.1 hw0pos
  have hmem : ∀ p ∈ Dom, ψ p ∈ Uc p.1 ∧ bottcherU p.1 (L p.1) (ψ p) = p.2 := fun p hp =>
    psiC_mem' (hL p.1) hp
  have hlog : ∀ p ∈ Dom, green_function p.1 (ψ p) = Real.log ‖p.2‖ := by
    intro p hp
    have h1 := log_norm_bottcherU (hL p.1).1 (hmem p hp).1
    rw [(hmem p hp).2] at h1
    exact h1.symm
  have hnrm : ContinuousAt (fun p : ℂ × ℂ => ‖p.2‖) (c0, w0) :=
    (continuous_norm.comp continuous_snd).continuousAt
  have hlogc : ContinuousAt (fun p : ℂ × ℂ => Real.log ‖p.2‖) (c0, w0) :=
    ContinuousAt.comp (g := Real.log) (f := fun p : ℂ × ℂ => ‖p.2‖)
      (Real.continuousAt_log (norm_ne_zero_iff.2 hw0)) hnrm
  -- local boundedness
  set B : ℝ := max (48 * (1 + (‖c0‖ + 1))) (Real.exp (Real.log ‖w0‖ + 1) + 1) with hB
  have hbd : ∀ᶠ p in 𝓝 (c0, w0), ψ p ∈ closedBall (0 : ℂ) B := by
    have hc1 : ∀ᶠ p in 𝓝 (c0, w0), ‖p.1‖ < ‖c0‖ + 1 :=
      (continuous_norm.comp continuous_fst).continuousAt.eventually
        (Iio_mem_nhds (show ‖c0‖ < ‖c0‖ + 1 by linarith))
    have hc2 : ∀ᶠ p in 𝓝 (c0, w0), Real.log ‖p.2‖ < Real.log ‖w0‖ + 1 :=
      hlogc.eventually (Iio_mem_nhds (show Real.log ‖w0‖ < Real.log ‖w0‖ + 1 by linarith))
    filter_upwards [hDom, hc1, hc2] with p hp h1 h2
    have := norm_le_of_green_le p.1 (B := Real.log ‖w0‖ + 1)
      (by rw [hlog p hp]; exact h2.le)
    rw [mem_closedBall, dist_zero_right]
    refine le_trans this (max_le_max ?_ ?_)
    · linarith
    · exact le_rfl
  refine (isCompact_closedBall (0 : ℂ) B).tendsto_nhds_of_unique_mapClusterPt hbd ?_
  intro z hzK hcl
  -- cluster values satisfy `G_{c₀}(z) = log |w₀|`
  have hG : green_function c0 z - Real.log ‖w0‖ = 0 := by
    have hF : ContinuousAt (fun q : (ℂ × ℂ) × ℂ => green_function q.1.1 q.2 - Real.log ‖q.1.2‖)
        ((c0, w0), z) := by
      have h1 : Continuous (fun q : (ℂ × ℂ) × ℂ => green_function q.1.1 q.2) :=
        Continuous.comp (g := fun p : ℂ × ℂ => green_function p.1 p.2)
          (f := fun q : (ℂ × ℂ) × ℂ => (q.1.1, q.2)) continuous_green_joint
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      have h2 : ContinuousAt (fun q : (ℂ × ℂ) × ℂ => Real.log ‖q.1.2‖) ((c0, w0), z) :=
        ContinuousAt.comp (g := fun p : ℂ × ℂ => Real.log ‖p.2‖) (f := Prod.fst) hlogc
          continuousAt_fst
      exact ContinuousAt.sub (f := fun q : (ℂ × ℂ) × ℂ => green_function q.1.1 q.2)
        (g := fun q : (ℂ × ℂ) × ℂ => Real.log ‖q.1.2‖) h1.continuousAt h2
    refine eq_zero_of_mapClusterPt (F := fun q : (ℂ × ℂ) × ℂ => green_function q.1.1 q.2 -
      Real.log ‖q.1.2‖) (f := ψ) (p0 := (c0, w0)) (z := z) hF hcl ?_
    filter_upwards [hDom] with p hp
    show green_function p.1 (ψ p) - Real.log ‖p.2‖ = 0
    rw [hlog p hp, sub_self]
  have hzU : z ∈ Uc c0 := by
    have h1 : green_function c0 0 < Real.log ‖w0‖ := (Real.lt_log_iff_exp_lt hw0pos).2 hp0
    show green_function c0 0 < green_function c0 z
    linarith
  -- cluster values satisfy `Φ_{c₀}(z) = w₀`
  have hΦ : bottcherU c0 (L c0) z - w0 = 0 := by
    have hF : ContinuousAt (fun q : (ℂ × ℂ) × ℂ => bottcherU q.1.1 (L q.1.1) q.2 - q.1.2)
        ((c0, w0), z) := by
      have h1 : ContinuousAt (fun q : ℂ × ℂ => bottcherU q.1 (L q.1) q.2) (c0, z) :=
        (continuousOn_phiJoint (fun c => (hL c).1)).continuousAt (isOpen_W.mem_nhds hzU)
      have h2 : ContinuousAt (fun q : (ℂ × ℂ) × ℂ => bottcherU q.1.1 (L q.1.1) q.2) ((c0, w0), z) :=
        ContinuousAt.comp (g := fun q : ℂ × ℂ => bottcherU q.1 (L q.1) q.2)
          (f := fun q : (ℂ × ℂ) × ℂ => (q.1.1, q.2)) h1
          ((continuousAt_fst.comp continuousAt_fst).prodMk continuousAt_snd)
      exact h2.sub (continuous_snd.comp continuous_fst).continuousAt
    refine eq_zero_of_mapClusterPt (F := fun q : (ℂ × ℂ) × ℂ =>
      bottcherU q.1.1 (L q.1.1) q.2 - q.1.2) (f := ψ) (p0 := (c0, w0)) (z := z) hF hcl ?_
    filter_upwards [hDom] with p hp
    show bottcherU p.1 (L p.1) (ψ p) - p.2 = 0
    rw [(hmem p hp).2, sub_self]
  have hΦ' : bottcherU c0 (L c0) z = bottcherU c0 (L c0) (ψ (c0, w0)) := by
    rw [(hmem (c0, w0) hp0).2]; exact sub_eq_zero.1 hΦ
  exact (hL c0).2.1 hzU (hmem (c0, w0) hp0).1 hΦ'

end PsiCont

section Ray

variable {c : ℂ} {ℓ ℓ' : ℂ → ℂ}

/-- The logarithm of `1 + c/z²` on `U_c` that is principal near `∞` is unique. -/
theorem IsBottcherLogU.eqOn (h : IsBottcherLogU c ℓ) (h' : IsBottcherLogU c ℓ') :
    EqOn ℓ ℓ' (Uc c) := by
  have : PreconnectedSpace (Uc c) := Subtype.preconnectedSpace (isConnected_Uc' c).isPreconnected
  have hc1 : Continuous (fun z : Uc c => ℓ z) := h.diff.continuousOn.domRestrict
  have hc2 : Continuous (fun z : Uc c => ℓ' z) := h'.diff.continuousOn.domRestrict
  obtain ⟨n, hn⟩ := MLC.Foundations.Wind.continuous_log_unique hc1 hc2
    (fun z => by rw [h.exp_eq z z.2, h'.exp_eq z z.2])
  set r : ℝ := farRadius c + 1 with hr
  have hr0 : 0 < r := by have := farRadius_nonneg c; linarith
  have hnorm : ‖(r : ℂ)‖ = r := by simp [Complex.norm_real, abs_of_pos hr0]
  have hfar : farRadius c < ‖(r : ℂ)‖ := by rw [hnorm, hr]; linarith
  have h1 := hn ⟨(r : ℂ), far_subset_Uc hfar⟩
  simp only [h.eq_log _ hfar, h'.eq_log _ hfar] at h1
  have h1' : (n : ℂ) * (2 * π * I) = 0 := by linear_combination (-1 : ℂ) * h1
  have hn0 : (n : ℂ) = 0 := by
    rcases mul_eq_zero.1 h1' with h2 | h2
    · exact h2
    · exact absurd h2 (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  intro z hz
  have := hn ⟨z, hz⟩
  simp only [hn0, zero_mul, add_zero] at this
  exact this

theorem bottcherU_congr (h : IsBottcherLogU c ℓ) (h' : IsBottcherLogU c ℓ') :
    EqOn (bottcherU c ℓ) (bottcherU c ℓ') (Uc c) := by
  intro z hz
  obtain ⟨n, hn⟩ := exists_orbit_beyond_far (Uc_notMem_K hz)
  unfold bottcherU
  rw [LamF_eq h.eq_log hn, LamF_eq h'.eq_log hn]
  unfold Epart
  congr 3
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [IsBottcherLogU.eqOn h h' (orbit_mem_Uc hz j)]

/-- The inverse Böttcher coordinate does not depend on the choice of the good logarithm. -/
theorem psiC_eq_of_good (h : GoodLog c ℓ) (h' : GoodLog c ℓ') {w : ℂ} (hw : w ∈ Omc c) :
    psiC c ℓ w = psiC c ℓ' w := by
  obtain ⟨hz, hzw⟩ := psiC_mem' h hw
  obtain ⟨hz', hzw'⟩ := psiC_mem' h' hw
  refine h'.2.1 hz hz' ?_
  rw [← bottcherU_congr h.1 h'.1 hz, hzw, hzw']

/-- The canonical choice of a good logarithm for each `c` (any two agree on `U_c`). -/
def LogChoice (c : ℂ) : ℂ → ℂ := Classical.choose (exists_goodLog c)

lemma goodLog_choice (c : ℂ) : GoodLog c (LogChoice c) := Classical.choose_spec (exists_goodLog c)

/-- **The inverse Böttcher coordinate of `f_c`**, defined for every `c` (inside and outside `M`)
on `{|w| > exp G_c(0)}`. -/
def psiU (c : ℂ) (w : ℂ) : ℂ := psiC c (LogChoice c) w

/-- **The dynamical ray** of angle `ξ` at the radius `s > exp G_c(0)` of `f_c`, for any `c`. -/
def dynRay (c : ℂ) (ξ s : ℝ) : ℂ := psiU c (paraRayPt ξ s)

lemma psiU_mem {w : ℂ} (hw : w ∈ Omc c) :
    psiU c w ∈ Uc c ∧ bottcherU c (LogChoice c) (psiU c w) = w :=
  psiC_mem' (goodLog_choice c) hw

/-- **Joint continuity of `ψ_c(w)` in `(c, w)`**, across the boundary of the Mandelbrot set. -/
theorem continuousOn_psiU : ContinuousOn (fun p : ℂ × ℂ => psiU p.1 p.2) Dom :=
  continuousOn_psiJoint goodLog_choice

lemma continuous_paraRayPt_joint : Continuous (fun p : ℝ × ℝ => paraRayPt p.1 p.2) := by
  unfold paraRayPt; fun_prop

/-- **Continuity of the dynamical rays in the parameter**: `(c, ξ, s) ↦ γ_c(ξ, s)` is continuous on
`{s > exp G_c(0)}`, for `c` inside and outside the Mandelbrot set. -/
theorem continuousOn_dynRay :
    ContinuousOn (fun p : ℂ × ℝ × ℝ => dynRay p.1 p.2.1 p.2.2)
      {p : ℂ × ℝ × ℝ | Real.exp (green_function p.1 0) < p.2.2} := by
  have hcont : Continuous (fun p : ℂ × ℝ × ℝ => (p.1, paraRayPt p.2.1 p.2.2)) := by
    have h2 : Continuous (fun p : ℂ × ℝ × ℝ => paraRayPt p.2.1 p.2.2) :=
      Continuous.comp (g := fun p : ℝ × ℝ => paraRayPt p.1 p.2) (f := fun p : ℂ × ℝ × ℝ => p.2)
        continuous_paraRayPt_joint continuous_snd
    exact continuous_fst.prodMk h2
  have hmap : MapsTo (fun p : ℂ × ℝ × ℝ => (p.1, paraRayPt p.2.1 p.2.2))
      {p : ℂ × ℝ × ℝ | Real.exp (green_function p.1 0) < p.2.2} Dom := by
    intro p hp
    have hp' : Real.exp (green_function p.1 0) < p.2.2 := hp
    have hs : 0 ≤ p.2.2 := le_of_lt (lt_trans (Real.exp_pos _) hp')
    have : ‖paraRayPt p.2.1 p.2.2‖ = p.2.2 := norm_paraRayPt _ hs
    show Real.exp (green_function p.1 0) < ‖paraRayPt p.2.1 p.2.2‖
    rw [this]; exact hp'
  exact ContinuousOn.comp (g := fun p : ℂ × ℂ => psiU p.1 p.2)
    (f := fun p : ℂ × ℝ × ℝ => (p.1, paraRayPt p.2.1 p.2.2)) continuousOn_psiU
    hcont.continuousOn hmap

end Ray

section RayProps

variable {c : ℂ}

lemma psiC_bottcherU' {ℓ : ℂ → ℂ} (h : GoodLog c ℓ) {z : ℂ} (hz : z ∈ Uc c) :
    psiC c ℓ (bottcherU c ℓ z) = z :=
  h.2.1 (psiC_mem' h (bottcherU_mem_Omc h.1 hz)).1 hz (psiC_mem' h (bottcherU_mem_Omc h.1 hz)).2

lemma one_le_exp_green_zero (c : ℂ) : 1 ≤ Real.exp (green_function c 0) :=
  Real.one_le_exp (green_function_nonneg c 0)

lemma paraRayPt_sq (ξ s : ℝ) : paraRayPt ξ s ^ 2 = paraRayPt (2 * ξ) (s ^ 2) := by
  unfold paraRayPt
  rw [mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma paraRayPt_mem_Omc {ξ s : ℝ} (hs : Real.exp (green_function c 0) < s) :
    paraRayPt ξ s ∈ Omc c := by
  have hs0 : 0 ≤ s := le_of_lt (lt_trans (Real.exp_pos _) hs)
  show Real.exp (green_function c 0) < ‖paraRayPt ξ s‖
  rw [norm_paraRayPt _ hs0]; exact hs

/-- A dynamical ray at radius `s` has Green's function `log s`. -/
theorem green_dynRay {ξ s : ℝ} (hs : Real.exp (green_function c 0) < s) :
    green_function c (dynRay c ξ s) = Real.log s := by
  have hs0 : 0 ≤ s := le_of_lt (lt_trans (Real.exp_pos _) hs)
  obtain ⟨hz, hΦ⟩ := psiU_mem (paraRayPt_mem_Omc (ξ := ξ) hs)
  have h1 := log_norm_bottcherU (goodLog_choice c).1 hz
  rw [hΦ, norm_paraRayPt _ hs0] at h1
  exact h1.symm

/-- **The functional equation of the rays**: `f_c(γ_c(ξ, s)) = γ_c(2ξ, s²)`. -/
theorem fc_dynRay {ξ s : ℝ} (hs : Real.exp (green_function c 0) < s) :
    fc c (dynRay c ξ s) = dynRay c (2 * ξ) (s ^ 2) := by
  obtain ⟨hz, hΦ⟩ := psiU_mem (paraRayPt_mem_Omc (ξ := ξ) hs)
  show fc c (psiU c (paraRayPt ξ s)) = psiU c (paraRayPt (2 * ξ) (s ^ 2))
  have hfz : fc c (psiU c (paraRayPt ξ s)) ∈ Uc c := by
    have := orbit_mem_Uc hz 1
    simpa [orbit_succ] using this
  have h1 : bottcherU c (LogChoice c) (fc c (psiU c (paraRayPt ξ s))) =
      paraRayPt (2 * ξ) (s ^ 2) := by
    rw [bottcherU_fc (goodLog_choice c).1 hz, hΦ, paraRayPt_sq]
  have h2 : psiU c (paraRayPt (2 * ξ) (s ^ 2)) = fc c (psiU c (paraRayPt ξ s)) := by
    rw [← h1]; exact psiC_bottcherU' (goodLog_choice c) hfz
  exact h2.symm

/-- **The dictionary, unified**: the point of the parameter ray `R_θ(r)` lies on the dynamical ray
`γ_c(θ, r)` of the parameter `c = R_θ(r)` itself. -/
theorem dynRay_paraRay {θ r : ℝ} (hr : 1 < r) :
    dynRay (paraRay θ r) θ r = paraRay θ r := by
  set c := paraRay θ r with hcdef
  have hc : c ∉ MandelbrotSet := paraRay_mem hr
  have h := ellOut_spec hc
  have hgood : GoodLog c (ellOut c) := ⟨h, bottcherU_injOn hc h, bottcherU_surjOn hc h⟩
  have hmem : c ∈ Uc c := self_mem_Uc hc
  have hΦ : bottcherU c (ellOut c) c = paraRayPt θ r := phiMExt_paraRay hr
  have hw : paraRayPt θ r ∈ Omc c := by rw [← hΦ]; exact bottcherU_mem_Omc h hmem
  show psiC c (LogChoice c) (paraRayPt θ r) = c
  rw [psiC_eq_of_good (goodLog_choice c) hgood hw, ← hΦ]
  exact psiC_bottcherU' hgood hmem

end RayProps

end

end MLC.Quadratic
