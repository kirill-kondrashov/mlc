import Mathlib.Analysis.Complex.Polynomial.Basic
import Mlc.Foundations.FRiemMontel
import Mlc.Foundations.FRiemMobius
import Mlc.Foundations.FRiemLog
import Mlc.Foundations.FHypAut
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Topology.Covering.LocalSection

/-!
# A bounded plane domain is covered by the disc

The universal cover of a bounded plane domain, holomorphically, by the square root trick of Koebe (for coverings: Fisher, Hubbard and Wittner, 1988). It is the base of the annular covers in `docs/plans/bounded_satellites.md`. Nothing of the external project is imported. That project has a proof by a sequence of square roots; here one minimizes `|P'(0)|` over all partial coverings.
Tau Ceti has universal covers of topological spaces, but no complex structure on them (searched on 2026-12-28).

* `IsDiscCov P V Y`: `P` is holomorphic on `V` without critical points, has values in `Y`, and every holomorphic map of the disc into `Y` lifts to `V`, through any point over a given one.
* `koebe_step`: if `U ⊆ 𝔻` omits a point `a`, a square root gives a map `q` with `|q'(0)| = 2 √|a| / (1 + |a|) < 1` that covers `U`.
* **`exists_discCov`**: for `Y ⊆ 𝔻` open and `0 ∈ Y` there is `P : 𝔻 → Y` with `IsDiscCov P 𝔻 Y` and `P 0 = 0`.
* `IsDiscCov.unique`: lifts are unique. **`IsDiscCov.exists_deck`**: for two points over the same point there is an automorphism `g` of the disc with `P ∘ g = P` that takes the first to the second; without fixed points if they are different. **`IsDiscCov.isCoveringMap`**: it is a covering map in the sense of topology.
-/

open Set Filter Topology Complex Metric
open scoped ComplexConjugate

namespace MLC.Waves

open MLC.Foundations MLC.Foundations.Riem

noncomputable section

/-- **A covering for maps of the disc.** -/
structure IsDiscCov (P : ℂ → ℂ) (V Y : Set ℂ) : Prop where
  isOpen : IsOpen V
  holo : DifferentiableOn ℂ P V
  maps : MapsTo P V Y
  ne : ∀ z ∈ V, deriv P z ≠ 0
  lift : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → MapsTo f (ball 0 1) Y → ∀ a ∈ ball (0 : ℂ) 1, ∀ b ∈ V, P b = f a → ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ MapsTo F (ball 0 1) V ∧ (∀ z ∈ ball (0 : ℂ) 1, P (F z) = f z) ∧ F a = b

lemma IsDiscCov.id {Y : Set ℂ} (hY : IsOpen Y) : IsDiscCov (fun z => z) Y Y :=
  ⟨hY, differentiableOn_id, fun _ h => h, fun z _ => by simp, fun f hf hm a _ b _ e => ⟨f, hf, hm, fun _ _ => rfl, e.symm⟩⟩

lemma IsDiscCov.comp {P Q : ℂ → ℂ} {V W Y : Set ℂ} (hP : IsDiscCov P W Y) (hQ : IsDiscCov Q V W) : IsDiscCov (P ∘ Q) V Y := by
  refine ⟨hQ.isOpen, hP.holo.comp hQ.holo hQ.maps, hP.maps.comp hQ.maps, fun z hz => ?_, fun f hf hm a ha b hb e => ?_⟩
  · rw [deriv_comp z (hP.holo.differentiableAt (hP.isOpen.mem_nhds (hQ.maps hz))) (hQ.holo.differentiableAt (hQ.isOpen.mem_nhds hz))]
    exact mul_ne_zero (hP.ne _ (hQ.maps hz)) (hQ.ne z hz)
  · obtain ⟨F, h1, h2, h3, h4⟩ := hP.lift f hf hm a ha (Q b) (hQ.maps hb) e
    obtain ⟨G, g1, g2, g3, g4⟩ := hQ.lift F h1 h2 a ha b hb h4.symm
    exact ⟨G, g1, g2, fun z hz => by rw [Function.comp_apply, g3 z hz, h3 z hz], g4⟩

/-- **The square root step.** -/
theorem koebe_step {U : Set ℂ} (hU : IsOpen U) (hU1 : U ⊆ ball 0 1) {a : ℂ} (ha : ‖a‖ < 1) (haU : a ∉ U) (ha0 : a ≠ 0) :
    ∃ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 1) ∧ MapsTo q (ball 0 1) (ball 0 1) ∧ q 0 = 0 ∧ ‖deriv q 0‖ = 2 * Real.sqrt ‖a‖ / (1 + ‖a‖) ∧ IsDiscCov q (ball 0 1 ∩ q ⁻¹' U) U := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-a) (n := 2) (by norm_num)
  have hsn : ‖s‖ ^ 2 = ‖a‖ := by rw [← norm_pow, hs, norm_neg]
  have hs1 : ‖s‖ < 1 := by nlinarith [norm_nonneg s]
  have hs0 : s ≠ 0 := by rintro rfl; exact ha0 (by simpa using hs.symm)
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  have hs' : ‖-s‖ < 1 := by rwa [norm_neg]
  set q : ℂ → ℂ := fun z => mobius (-a) (mobius (-s) z ^ 2) with hq
  have hsq : MapsTo (fun z => mobius (-s) z ^ 2) (ball 0 1) (ball 0 1) := fun z hz => by
    have h1 := mem_ball_zero_iff.1 (mapsTo_mobius hs' hz)
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero
  have hqd : DifferentiableOn ℂ q (ball 0 1) := (differentiableOn_mobius ha').comp ((differentiableOn_mobius hs').pow 2) hsq
  have hqm : MapsTo q (ball 0 1) (ball 0 1) := (mapsTo_mobius ha').comp hsq
  have hm0 : mobius (-s) 0 = s := by simp [mobius]
  have hq0 : q 0 = 0 := by simp only [hq]; rw [hm0, hs]; simp [mobius]
  have hder : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt q ((1 - conj (-a) * (-a)) / (1 - conj (-a) * mobius (-s) z ^ 2) ^ 2 * (2 * mobius (-s) z * ((1 - conj (-s) * (-s)) / (1 - conj (-s) * z) ^ 2))) z := fun z hz => by
    have h1 := hasDerivAt_mobius (one_sub_conj_mul_ne_zero hs' (mem_ball_zero_iff.1 hz))
    have h2 := h1.pow 2
    have h3 := hasDerivAt_mobius (one_sub_conj_mul_ne_zero ha' (mem_ball_zero_iff.1 (hsq hz)))
    have h4 := h3.comp z h2
    have h5 : mobius (-a) ∘ (mobius (-s) ^ 2) = q := rfl
    rw [h5] at h4
    refine h4.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  refine ⟨q, hqd, hqm, hq0, ?_, hqd.continuousOn.isOpen_inter_preimage isOpen_ball hU, hqd.mono inter_subset_left, fun z hz => hz.2, fun z hz => ?_, fun f hf hm a₀ ha₀ b hb e => ?_⟩
  · have h1 := (hder 0 (mem_ball_self one_pos)).deriv
    rw [hm0, hs] at h1
    have h2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have h3 := norm_one_sub_conj_mul_self ha'
    have h4 := norm_one_sub_conj_mul_self hs'
    rw [norm_neg] at h3 h4
    rw [h1, norm_mul, norm_div, norm_pow, h3, norm_mul, norm_mul, norm_div, norm_pow, h4, mul_zero, sub_zero, norm_one, hsn, ← hsn, Real.sqrt_sq (norm_nonneg s), hsn]
    have h5 : ‖(2 : ℂ)‖ = 2 := by simp
    have h6 : 1 - ‖a‖ ≠ 0 := by linarith
    have h7 : 1 + ‖a‖ ≠ 0 := by linarith [norm_nonneg a]
    rw [h5, show 1 - ‖a‖ ^ 2 = (1 - ‖a‖) * (1 + ‖a‖) by ring]
    field_simp
  · rw [(hder z hz.1).deriv]
    have hz1 := mem_ball_zero_iff.1 hz.1
    have h1 : mobius (-s) z ≠ 0 := fun h0 => haU (by
      have h2 := hz.2
      simp only [hq, mem_preimage, h0] at h2
      simpa [mobius] using h2)
    refine mul_ne_zero (div_ne_zero (one_sub_conj_mul_self_ne_zero ha') (pow_ne_zero 2 (one_sub_conj_mul_ne_zero ha' (mem_ball_zero_iff.1 (hsq hz.1))))) (mul_ne_zero (mul_ne_zero two_ne_zero h1) (div_ne_zero (one_sub_conj_mul_self_ne_zero hs') (pow_ne_zero 2 (one_sub_conj_mul_ne_zero hs' hz1))))
  · -- the square root of `mobius a ∘ f`
    have hf1 : MapsTo f (ball 0 1) (ball 0 1) := fun z hz => hU1 (hm hz)
    have hg : DifferentiableOn ℂ (fun z => mobius a (f z)) (ball 0 1) := (differentiableOn_mobius ha).comp hf hf1
    have hg0 : ∀ z ∈ ball (0 : ℂ) 1, mobius a (f z) ≠ 0 := fun z hz h0 => haU (((mobius_eq_zero_iff ha (mem_ball_zero_iff.1 (hf1 hz))).1 h0) ▸ hm hz)
    obtain ⟨k, hk, hk2⟩ := exists_sqrt_of_isSimplyConnected isOpen_ball (isSimplyConnected_of_convex (convex_ball (0 : ℂ) 1) ⟨0, mem_ball_self one_pos⟩) hg hg0
    -- the sign at the base point
    have hb1 := mem_ball_zero_iff.1 hb.1
    have hsb := norm_mobius_lt hs' hb1
    have hbase : mobius (-s) b ^ 2 = k a₀ ^ 2 := by
      rw [hk2 a₀ ha₀, ← e]
      simp only [hq]
      have := mobius_mobius_neg ha (w := mobius (-s) b ^ 2) (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hsb two_ne_zero)
      exact this.symm
    obtain ⟨k', hk', hk2', hk0'⟩ : ∃ k' : ℂ → ℂ, DifferentiableOn ℂ k' (ball 0 1) ∧ (∀ z ∈ ball (0 : ℂ) 1, k' z ^ 2 = mobius a (f z)) ∧ k' a₀ = mobius (-s) b := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hbase with h1 | h1
      · exact ⟨k, hk, hk2, h1.symm⟩
      · exact ⟨fun z => -k z, hk.neg, fun z hz => by rw [neg_sq, hk2 z hz], h1.symm⟩
    have hkn : ∀ z ∈ ball (0 : ℂ) 1, ‖k' z‖ < 1 := fun z hz => by
      have h1 : ‖k' z‖ ^ 2 < 1 := by rw [← norm_pow, hk2' z hz]; exact norm_mobius_lt ha (mem_ball_zero_iff.1 (hf1 hz))
      nlinarith [norm_nonneg (k' z)]
    have hF : ∀ z ∈ ball (0 : ℂ) 1, q (mobius s (k' z)) = f z := fun z hz => by
      simp only [hq]
      rw [mobius_neg_mobius hs1 (hkn z hz), hk2' z hz, mobius_neg_mobius ha (mem_ball_zero_iff.1 (hf1 hz))]
    have hFm : ∀ z ∈ ball (0 : ℂ) 1, mobius s (k' z) ∈ ball (0 : ℂ) 1 := fun z hz => mem_ball_zero_iff.2 (norm_mobius_lt hs1 (hkn z hz))
    refine ⟨fun z => mobius s (k' z), (differentiableOn_mobius hs1).comp hk' fun z hz => mem_ball_zero_iff.2 (hkn z hz), fun z hz => ⟨hFm z hz, ?_⟩, hF, ?_⟩
    · rw [mem_preimage, hF z hz]; exact hm hz
    · simp only
      rw [hk0', mobius_mobius_neg hs1 hb1]

/-- **The universal covering of a bounded domain.** -/
theorem exists_discCov {Y : Set ℂ} (hY : IsOpen Y) (hY1 : Y ⊆ ball 0 1) (h0 : (0 : ℂ) ∈ Y) : ∃ P : ℂ → ℂ, IsDiscCov P (ball 0 1) Y ∧ P 0 = 0 := by
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- the derivatives of the partial coverings
  set S : Set ℝ := {d | ∃ (P : ℂ → ℂ) (U : Set ℂ), DifferentiableOn ℂ P (ball 0 1) ∧ MapsTo P (ball 0 1) (ball 0 1) ∧ U ⊆ ball 0 1 ∧ (0 : ℂ) ∈ U ∧ P 0 = 0 ∧ IsDiscCov P U Y ∧ ‖deriv P 0‖ = d} with hS
  have hSne : S.Nonempty := ⟨_, fun z => z, Y, differentiableOn_id, fun _ h => h, hY1, h0, rfl, IsDiscCov.id hY, rfl⟩
  obtain ⟨δ, hδ, hδY⟩ := Metric.isOpen_iff.1 hY 0 h0
  have hlow : ∀ d ∈ S, δ ≤ d := by
    rintro _ ⟨P, U, hP, hPm, hU1, hU0, hP0, hcov, rfl⟩
    obtain ⟨F, hF, hFm, hPF, hF0⟩ := hcov.lift (fun z => δ * z) (by fun_prop) (fun z hz => hδY (by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      nlinarith [mem_ball_zero_iff.1 hz, norm_nonneg z])) 0 hb0 0 hU0 (by simp [hP0])
    have h1 : ‖deriv F 0‖ ≤ 1 := by
      have := Complex.norm_deriv_le_div_of_mapsTo_ball hF (R₂ := 1) (fun z hz => by rw [hF0]; exact ball_subset_closedBall (hU1 (hFm hz))) one_pos
      simpa using this
    have h2 : HasDerivAt (fun z => P (F z)) (deriv P 0 * deriv F 0) 0 := by
      have a1 := (hF.differentiableAt (isOpen_ball.mem_nhds hb0)).hasDerivAt
      have a2 : HasDerivAt P (deriv P 0) (F 0) := by rw [hF0]; exact (hP.differentiableAt (isOpen_ball.mem_nhds hb0)).hasDerivAt
      exact a2.comp 0 a1
    have h3 : HasDerivAt (fun z => P (F z)) (δ : ℂ) 0 := by
      have a1 : HasDerivAt (fun z : ℂ => (δ : ℂ) * z) δ 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (δ : ℂ)
      exact a1.congr_of_eventuallyEq (by filter_upwards [isOpen_ball.mem_nhds hb0] with z hz using hPF z hz)
    have h4 := congrArg norm (h2.unique h3)
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hδ] at h4
    nlinarith [norm_nonneg (deriv P 0)]
  set m := sInf S with hm
  have hm0 : 0 < m := hδ.trans_le (le_csInf hSne hlow)
  have hmle : ∀ d ∈ S, m ≤ d := fun d hd => csInf_le ⟨δ, hlow⟩ hd
  -- a minimizing sequence
  have hex : ∀ n : ℕ, ∃ d ∈ S, d < m * (1 + 1 / ((n : ℝ) + 1)) := fun n => exists_lt_of_csInf_lt hSne (by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    nlinarith)
  choose d hdS hdlt using hex
  choose P U hP hPm hU1 hU0 hP0 hcov hPd using hdS
  -- the domains exhaust the disc
  have hexh : ∀ ρ : ℝ, ρ < 1 → ∀ᶠ n in atTop, ball (0 : ℂ) ρ ⊆ U n := by
    intro ρ hρ
    rcases le_or_gt ρ 0 with hρ0 | hρ0
    · rw [ball_eq_empty.2 hρ0]; exact .of_forall fun n => empty_subset _
    set c : ℝ := (1 - Real.sqrt ρ) ^ 2 / 2 with hc
    have hsρ : Real.sqrt ρ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hρ
    have hc0 : 0 < c := by have : 0 < 1 - Real.sqrt ρ := by linarith
                           positivity
    have hlim : Tendsto (fun n : ℕ => m * (1 + 1 / ((n : ℝ) + 1)) * (1 - c)) atTop (𝓝 (m * (1 + 0) * (1 - c))) :=
      ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul m).mul_const _
    have hlt : m * (1 + 0) * (1 - c) < m := by nlinarith
    filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with n hn a ha
    by_contra haU
    have ha1 : ‖a‖ < ρ := mem_ball_zero_iff.1 ha
    have ha0 : a ≠ 0 := by rintro rfl; exact haU (hU0 n)
    obtain ⟨q, hq, hqm, hq0, hqd, hqc⟩ := koebe_step (hcov n).isOpen (hU1 n) (ha1.trans hρ) haU ha0
    -- the factor is at most `1 - c`
    have hfac : ‖deriv q 0‖ ≤ 1 - c := by
      have h1 : Real.sqrt ‖a‖ ≤ Real.sqrt ρ := Real.sqrt_le_sqrt ha1.le
      have h2 := Real.sq_sqrt (norm_nonneg a)
      have h3 := Real.sqrt_nonneg ‖a‖
      have h4 : 0 < 1 + ‖a‖ := by linarith [norm_nonneg a]
      rw [hqd, div_le_iff₀ h4, hc]
      have h5 : (1 - Real.sqrt ρ) ^ 2 ≤ (1 - Real.sqrt ‖a‖) ^ 2 := by nlinarith
      have h6 : ‖a‖ ≤ 1 := by linarith
      nlinarith [sq_nonneg (1 - Real.sqrt ρ)]
    have hnew : ‖deriv (P n ∘ q) 0‖ ∈ S := by
      refine ⟨P n ∘ q, ball 0 1 ∩ q ⁻¹' U n, (hP n).comp hq hqm, (hPm n).comp hqm, inter_subset_left, ⟨hb0, by rw [mem_preimage, hq0]; exact hU0 n⟩, by rw [Function.comp_apply, hq0, hP0 n], (hcov n).comp hqc, rfl⟩
    have h1 := hmle _ hnew
    have h2 : deriv (P n ∘ q) 0 = deriv (P n) 0 * deriv q 0 := by
      have a1 := (hP n).differentiableAt (isOpen_ball.mem_nhds hb0)
      rw [← hq0] at a1
      have := deriv_comp (0 : ℂ) a1 (hq.differentiableAt (isOpen_ball.mem_nhds hb0))
      rwa [hq0] at this
    rw [h2, norm_mul, hPd n] at h1
    have hc1 : 0 ≤ 1 - c := (norm_nonneg _).trans hfac
    have h3 : d n * ‖deriv q 0‖ ≤ m * (1 + 1 / ((n : ℝ) + 1)) * (1 - c) := mul_le_mul (hdlt n).le hfac (norm_nonneg _) (by positivity)
    linarith
  -- a limit
  obtain ⟨R, φ, hφ, hconv, hR⟩ := montel_of_bounded isOpen_ball hP (M := 1) fun n z hz => (mem_ball_zero_iff.1 (hPm n hz)).le
  have hdconv := hconv.deriv (.of_forall fun n => hP (φ n)) isOpen_ball
  have hR0 : m ≤ ‖deriv R 0‖ := by
    refine ge_of_tendsto ((hdconv.tendsto_at hb0).norm) (.of_forall fun n => ?_)
    simp only [Function.comp_apply]
    exact hmle _ ⟨P (φ n), U (φ n), hP _, hPm _, hU1 _, hU0 _, hP0 _, hcov _, rfl⟩
  have hR00 : R 0 = 0 := tendsto_nhds_unique (hconv.tendsto_at hb0) (by simp only [hP0]; exact tendsto_const_nhds)
  have hconn : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball _ _).isPreconnected
  have hnc : ∀ v, ¬ ∀ z ∈ ball (0 : ℂ) 1, R z = v := fun v h => by
    have h1 : deriv R 0 = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ => v) (by filter_upwards [isOpen_ball.mem_nhds hb0] with z hz using h z hz)]
      simp
    rw [h1, norm_zero] at hR0
    linarith
  -- a point of the disc is in the domains from some index on
  have hin : ∀ z ∈ ball (0 : ℂ) 1, ∃ ε > 0, ∀ᶠ n in atTop, ball (0 : ℂ) 1 ∩ ball z ε ⊆ U (φ n) := fun z hz => by
    have hz1 := mem_ball_zero_iff.1 hz
    obtain ⟨ρ, h1, h2⟩ := exists_between hz1
    refine ⟨ρ - ‖z‖, by linarith, (hφ.tendsto_atTop.eventually (hexh ρ h2)).mono fun n hn w hw => hn ?_⟩
    have h3 := mem_ball_iff_norm.1 hw.2
    rw [mem_ball_zero_iff]
    calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ < ρ := by linarith
  have hval : ∀ z ∈ ball (0 : ℂ) 1, R z ∈ Y := fun z hz => by
    obtain ⟨ε, hε, hU⟩ := hin z hz
    obtain ⟨n, ⟨w, hw, hwv⟩, hn⟩ := ((TauCeti.hurwitz_eventually_exists_eq isOpen_ball hconn (.of_forall fun n => hP (φ n)) hconv hz rfl (hnc _) hε).and hU).exists
    rw [← hwv]
    exact (hcov (φ n)).maps (hn hw)
  refine ⟨R, ⟨isOpen_ball, hR, hval, fun z hz h0' => ?_, fun f hf hfm a ha b hb e => ?_⟩, hR00⟩
  · -- a critical point of the limit is a limit of critical points
    have hnc' : ¬ ∀ z ∈ ball (0 : ℂ) 1, deriv R z = 0 := fun h => by
      rw [h 0 hb0, norm_zero] at hR0
      linarith
    obtain ⟨ε, hε, hU⟩ := hin z hz
    obtain ⟨n, ⟨w, hw, hwv⟩, hn⟩ := ((TauCeti.hurwitz_eventually_exists_eq isOpen_ball hconn (.of_forall fun n => (hP (φ n)).deriv isOpen_ball) hdconv hz h0' hnc' hε).and hU).exists
    exact (hcov (φ n)).ne w (hn hw) hwv
  · -- the lifts converge
    have hpts : ∀ k : ℕ, ∃ n ≥ k, ∃ w ∈ U (φ n), ‖w - b‖ < 1 / ((k : ℝ) + 1) ∧ P (φ n) w = f a := fun k => by
      obtain ⟨ε, hε, hU⟩ := hin b hb
      obtain ⟨n, ⟨⟨w, hw, hwv⟩, hn⟩, hk⟩ := (((TauCeti.hurwitz_eventually_exists_eq isOpen_ball hconn (.of_forall fun n => hP (φ n)) hconv hb e (hnc _) (lt_min hε (show 0 < 1 / ((k : ℝ) + 1) by positivity))).and hU).and (eventually_ge_atTop k)).exists
      exact ⟨n, hk, w, hn ⟨hw.1, ball_subset_ball (min_le_left _ _) hw.2⟩, (mem_ball_iff_norm.1 hw.2).trans_le (min_le_right _ _), hwv⟩
    choose N hN w hwU hwb hwv using hpts
    have hlifts := fun k => (hcov (φ (N k))).lift f hf hfm a ha (w k) (hwU k) (hwv k)
    choose F hF hFm hPF hFa using hlifts
    obtain ⟨G, χ, hχ, hGconv, hG⟩ := montel_of_bounded isOpen_ball hF (M := 1) fun k z hz => (mem_ball_zero_iff.1 (hU1 _ (hFm k hz))).le
    have hGa : G a = b := by
      refine tendsto_nhds_unique (hGconv.tendsto_at ha) ?_
      simp only [hFa]
      refine (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (hwb k).le) tendsto_one_div_add_atTop_nhds_zero_nat)).comp hχ.tendsto_atTop
    have hGle : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1 := fun z hz => le_of_tendsto (hGconv.tendsto_at hz).norm (.of_forall fun k => (mem_ball_zero_iff.1 (hU1 _ (hFm _ hz))).le)
    have hGm : MapsTo G (ball 0 1) (ball 0 1) := fun z hz => by
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (hGle z hz) fun h1 => ?_
      have hmax : IsMaxOn (norm ∘ G) (ball 0 1) z := fun x hx => by simp only [Function.comp_apply, mem_ofPred_eq, h1]; exact hGle x hx
      have h2 := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hconn isOpen_ball hG hz hmax ha
      simp only [Function.comp_apply, Function.const_apply, h1, hGa] at h2
      exact (mem_ball_zero_iff.1 hb).ne h2
    refine ⟨G, hG, hGm, fun z hz => ?_, hGa⟩
    -- `P (F z) = f z` passes to the limit
    have hsub : Tendsto (fun k => N (χ k)) atTop atTop := tendsto_atTop_mono (fun k => hN (χ k)) hχ.tendsto_atTop
    have h1 : Tendsto (fun k => P (φ (N (χ k))) (F (χ k) z)) atTop (𝓝 (R (G z))) := by
      have h2 : TendstoLocallyUniformlyOn (fun k => P (φ (N (χ k)))) R atTop (ball 0 1) := fun u hu x hx => by
        obtain ⟨t, ht, h3⟩ := hconv u hu x hx
        exact ⟨t, ht, hsub.eventually h3⟩
      exact h2.tendsto_comp (hR.continuousOn _ (hGm hz)) (hGm hz) (tendsto_nhdsWithin_iff.2 ⟨hGconv.tendsto_at hz, .of_forall fun k => hU1 _ (hFm _ hz)⟩)
    refine tendsto_nhds_unique h1 ?_
    simp only [hPF _ z hz]
    exact tendsto_const_nhds

namespace IsDiscCov

variable {P : ℂ → ℂ} {V Y : Set ℂ}

/-- **Lifts are unique.** -/
theorem unique (hP : IsDiscCov P V Y) {F G : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hG : DifferentiableOn ℂ G (ball 0 1)) (hFm : MapsTo F (ball 0 1) V)
    (h : ∀ z ∈ ball (0 : ℂ) 1, P (F z) = P (G z)) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (e : F a = G a) : EqOn F G (ball 0 1) := by
  have h1 := ((hP.holo.analyticOnNhd hP.isOpen) (F a) (hFm ha)).hasStrictDerivAt.eventually_left_inverse (hP.ne _ (hFm ha))
  have hFc : Tendsto F (𝓝 a) (𝓝 (F a)) := (hF.differentiableAt (isOpen_ball.mem_nhds ha)).continuousAt
  have hGc : Tendsto G (𝓝 a) (𝓝 (F a)) := by rw [e]; exact (hG.differentiableAt (isOpen_ball.mem_nhds ha)).continuousAt
  refine (hF.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq (hG.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected ha ?_
  filter_upwards [hFc.eventually h1, hGc.eventually h1, isOpen_ball.mem_nhds ha] with z h2 h3 hz
  rw [← h2, ← h3, h z hz]

/-- **Deck transformations.** For two points over the same point there is an automorphism of the disc over the identity that takes the first to the second. If they are different, it has no fixed point. -/
theorem exists_deck (hP : IsDiscCov P (ball 0 1) Y) {b b' : ℂ} (hb : b ∈ ball (0 : ℂ) 1) (hb' : b' ∈ ball (0 : ℂ) 1) (e : P b = P b') :
    ∃ g : ℂ → ℂ, Hyp.IsDiscAut g ∧ (∀ z ∈ ball (0 : ℂ) 1, P (g z) = P z) ∧ g b = b' ∧ (b ≠ b' → ∀ z ∈ ball (0 : ℂ) 1, g z ≠ z) := by
  obtain ⟨g, hg, hgm, hgP, hgb⟩ := hP.lift P hP.holo hP.maps b hb b' hb' e.symm
  obtain ⟨k, hk, hkm, hkP, hkb⟩ := hP.lift P hP.holo hP.maps b' hb' b hb e
  have h1 : EqOn (k ∘ g) _root_.id (ball 0 1) := hP.unique (hk.comp hg hgm) differentiableOn_id (hkm.comp hgm) (fun z hz => by rw [Function.comp_apply, hkP _ (hgm hz), hgP z hz]; rfl) hb (by rw [Function.comp_apply, hgb, hkb]; rfl)
  have h2 : EqOn (g ∘ k) _root_.id (ball 0 1) := hP.unique (hg.comp hk hkm) differentiableOn_id (hgm.comp hkm) (fun z hz => by rw [Function.comp_apply, hgP _ (hkm hz), hkP z hz]; rfl) hb' (by rw [Function.comp_apply, hkb, hgb]; rfl)
  refine ⟨g, ⟨hg, hgm, k, hk, hkm, h1, h2⟩, hgP, hgb, fun hne z hz hfix => hne ?_⟩
  have h3 := hP.unique hg differentiableOn_id hgm (fun x hx => hgP x hx) hz hfix hb
  rw [hgb] at h3
  exact h3.symm

/-- **It is a covering map in the sense of topology.** -/
theorem isCoveringMap (hP : IsDiscCov P (ball 0 1) Y) (hY : IsOpen Y) : IsCoveringMap (hP.maps.restrict P _ _) := by
  have : LocallyConnectedSpace Y := hY.locallyConnectedSpace
  refine IsCoveringMap.of_isLocallyInjective_of_forall_exists_section (hP.holo.continuousOn.mapsToRestrict hP.maps) ?_ (T2Space.isSeparatedMap _) fun y => ?_
  · -- locally injective, since the derivative is not zero
    intro z
    have h1 := ((hP.holo.analyticOnNhd hP.isOpen) z z.2).hasStrictDerivAt.eventually_left_inverse (hP.ne _ z.2)
    obtain ⟨O, hO, hOo, hzO⟩ := _root_.eventually_nhds_iff.1 h1
    refine ⟨((fun x : ball (0 : ℂ) 1 => (x : ℂ)) ⁻¹' O), hOo.preimage continuous_subtype_val, hzO, fun a (ha : (a : ℂ) ∈ O) b (hb : (b : ℂ) ∈ O) e => Subtype.ext ?_⟩
    rw [← hO a ha, ← hO b hb, show P a = P b from congrArg Subtype.val e]
  · -- a disc around `y` has a section through every point over it
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hY y y.2
    have hUo : IsOpen ((fun x : Y => (x : ℂ)) ⁻¹' ball (y : ℂ) ε) := isOpen_ball.preimage continuous_subtype_val
    have hyU : y ∈ (fun x : Y => (x : ℂ)) ⁻¹' ball (y : ℂ) ε := by rw [mem_preimage]; exact mem_ball_self hε
    refine ⟨_, hUo.mem_nhds hyU, fun e he => ?_⟩
    replace he : P e ∈ ball (y : ℂ) ε := he
    have hεc : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.ne'
    have hm : MapsTo (fun z : ℂ => (y : ℂ) + ε * z) (ball 0 1) Y := fun z hz => hball (by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hε]
      nlinarith [mem_ball_zero_iff.1 hz])
    have hin : ∀ x : ℂ, x ∈ ball (y : ℂ) ε → (x - y) / ε ∈ ball (0 : ℂ) 1 := fun x hx => by
      rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hε, div_lt_one hε]
      exact mem_ball_iff_norm.1 hx
    have hback : ∀ x : ℂ, (y : ℂ) + ε * ((x - y) / ε) = x := fun x => by rw [mul_div_cancel₀ _ hεc]; ring
    obtain ⟨F, hF, hFm, hPF, hFe⟩ := hP.lift _ (by fun_prop) hm _ (hin _ he) e e.2 (hback _).symm
    classical
    -- the section as a function on the plane
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℂ → ℂ, (∀ x ∈ ball (y : ℂ) ε, k x = F ((x - y) / ε)) ∧ ∀ x, k x ∈ ball (0 : ℂ) 1 := by
      refine ⟨fun x => if x ∈ ball (y : ℂ) ε then F ((x - y) / ε) else e, fun x hx => ite_eq_left hx, fun x => ?_⟩
      by_cases hx : x ∈ ball (y : ℂ) ε
      · simp only [ite_eq_left hx]; exact hFm (hin x hx)
      · simp only [ite_eq_right hx]; exact e.2
    have hkc : ContinuousOn k (ball (y : ℂ) ε) := (hF.continuousOn.comp (f := fun x : ℂ => (x - y) / ε) (by fun_prop) hin).congr hk1
    refine ⟨fun x => ⟨k x, hk2 x⟩, ?_, fun x hx => Subtype.ext ?_, Subtype.ext ?_⟩
    · exact Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hkc.comp continuous_subtype_val.continuousOn fun x hx => hx)
    · change P (k x) = x
      rw [hk1 x hx, hPF _ (hin x hx)]
      exact hback x
    · change k (P e) = e
      rw [hk1 _ he]
      exact hFe

end IsDiscCov

end

end MLC.Waves
