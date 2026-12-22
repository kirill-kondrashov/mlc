import Mlc.Research.Wave.WDYOptimal
/-!
# A bound for the modulus that does not depend on the range domain

The optimal modulus of a level (`optimalModulus`, `WDYOptimal.lean`) is a supremum over all
quadratic-like restrictions of `f_c^q` with a given filled Julia set. At level `0` (`q = 1`) it is
infinite (`optimalModulus_one_eq_top`): the range domain can be a huge disc. This module shows that the
supremum is finite from level `1` on, *given the Riemann–Hurwitz consequence for degree `2`*.

* **Theorem `extWidth_loopFamily_le_of_outside_point`** (a Teichmüller-type bound). If `K ⊆ V`, `V` is
  bounded, `a, z ∈ K` with `δ ≤ |z - a|`, and a point `e` with `|e - a| ≤ T` lies outside `V`, then the
  extremal width of the loops of `V ∖ K` that separate `K` from the complement of `V` is at most
  `2π log (8 (T + δ) / δ) / (log 2)²`, for every such `V`. The metric is `1 / |z - a|` on a ring; a loop
  of the family meets the segment `[a, e]`, so it cannot lie outside the ring.
* **`RiemannHurwitzDegreeTwo`**: the statement that a quadratic-like map has at most one critical
  point. It is a theorem of the literature (the Riemann–Hurwitz formula for proper maps of simply
  connected domains) and is *not* proved here; it is a hypothesis of the results below, never an axiom.
* **Theorem `PolynomialLike.critical_value_not_mem_cod`**: a quadratic-like restriction of `f_c^q` whose
  domain contains `0` and with `f_c^{q-1}(0) ≠ 0` does not contain the critical value `c` in its range
  domain. A preimage `z ∈ U` of `c` has `f_c^{q-1}(z) = 0`, so it is a critical point of `f_c^q`, hence
  equals `0`.
* **Theorem `optimalModulus_lt_top`**: the optimal modulus of a level whose filled Julia set contains `0`
  and a second point, with `f_c^{q-1}(0) ≠ 0`, is finite.

Not proved: the Riemann–Hurwitz hypothesis (`FD.1.4`), and that the optimal modulus is positive for
every level of a chain beyond what a given level provides (`FD.3.4.5.1`).
-/

namespace MLC.Research.WDY

open MeasureTheory ENNReal Set Metric Filter Topology Real MLC.Quadratic MLC.Research

noncomputable section

/-! ### A crossing lemma on a sub-ring -/

section Crossing

variable {γ : ℝ → ℂ} {c : ℂ}

/-- A loop that meets the disk of radius `s` around `c` and reaches the distance `2s` has `ρ`-length at
least `log 2` for the metric `1 / |z - c|` on any ring `r ≤ |z - c| ≤ R` that contains the ring
`s ≤ |z - c| ≤ 2s`. -/
lemma log_two_le_rhoLength_sub (hγ : IsLoop γ) {r s R : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (h2s : 2 * s ≤ R) (hne : ∀ t, γ t ≠ c) {a b : ℝ} (ha : ‖γ a - c‖ < s)
    (hb : 2 * s < ‖γ b - c‖) :
    ENNReal.ofReal (Real.log 2) ≤ rhoLength (ringMetric c r R) (loopMeasure γ) := by
  have hs : 0 < s := hr.trans_le hrs
  obtain ⟨a', ha01, hγa⟩ := hγ.exists_mem_Icc a
  obtain ⟨b', hb01, hγb⟩ := hγ.exists_mem_Icc b
  rw [← hγa] at ha
  rw [← hγb] at hb
  have hpos : ∀ t, 0 < ‖γ t - c‖ := fun t => norm_pos_iff.2 (sub_ne_zero.2 (hne t))
  have hfc : Continuous fun t => Real.log ‖γ t - c‖ :=
    (hγ.continuous.sub continuous_const).norm.log fun t => (hpos t).ne'
  set S : Set ℝ := uIcc a' b' ∩ (fun t => Real.log ‖γ t - c‖) ⁻¹'
    Icc (Real.log s) (Real.log (2 * s)) with hSdef
  have hS : MeasurableSet S := measurableSet_uIcc.inter (hfc.measurable measurableSet_Icc)
  have hS01 : S ⊆ Icc (0 : ℝ) 1 := fun t ht => uIcc_subset_Icc ha01 hb01 ht.1
  have hρS : ∀ t ∈ S, ringMetric c r R (γ t) = ENNReal.ofReal ‖γ t - c‖⁻¹ := by
    intro t ht
    have h1 := ht.2.1
    have h2 := ht.2.2
    have hl : s ≤ ‖γ t - c‖ := (Real.log_le_log_iff hs (hpos t)).1 h1
    have hu : ‖γ t - c‖ ≤ 2 * s := (Real.log_le_log_iff (hpos t) (by positivity)).1 h2
    simp [ringMetric, hrs.trans hl, hu.trans h2s]
  have hI : Icc (Real.log s) (Real.log (2 * s)) ⊆ (fun t => Real.log ‖γ t - c‖) '' S := by
    intro y hy
    have hfa : Real.log ‖γ a' - c‖ < Real.log s := Real.log_lt_log (hpos a') ha
    have hfb : Real.log (2 * s) < Real.log ‖γ b' - c‖ := Real.log_lt_log (by positivity) hb
    have hy' : y ∈ uIcc (Real.log ‖γ a' - c‖) (Real.log ‖γ b' - c‖) :=
      Set.mem_uIcc.2 (Or.inl ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    obtain ⟨t, ht, hty⟩ := intermediate_value_uIcc hfc.continuousOn hy'
    have hty' : Real.log ‖γ t - c‖ = y := hty
    exact ⟨t, ⟨ht, show Real.log ‖γ t - c‖ ∈ Icc (Real.log s) (Real.log (2 * s)) by
      rw [hty']; exact hy⟩, hty⟩
  have h := volume_le_rhoLength_loopMeasure hγ (measurable_ringMetric c r R) hS hS01 (c := c)
    hρS (fun t _ => hasDerivAt_log_norm_sub hγ hne t)
    (fun t _ => abs_deriv_log_norm_le hne t) hI
  rwa [Real.volume_Icc, Real.log_mul two_ne_zero hs.ne', add_sub_cancel_right] at h

end Crossing

/-! ### A bound independent of the range domain -/

/-- **A Teichmüller-type bound.** `K ⊆ V`, `V` bounded, `a, z ∈ K`, `δ ≤ |z - a|`, and a point `e ∉ V` with
`|e - a| ≤ T`: the loops of `V ∖ K` that separate `K` from the complement of `V` have extremal width at
most `2π log (8 (T + δ) / δ) / (log 2)²`, whatever the size of `V`. -/
theorem extWidth_loopFamily_le_of_outside_point {K V : Set ℂ} {a z e : ℂ} {T δ : ℝ} (hδ : 0 < δ)
    (hbdd : Bornology.IsBounded V) (ha : a ∈ K) (hz : z ∈ K) (hzδ : δ ≤ dist z a) (he : e ∉ V)
    (heT : dist e a ≤ T) :
    extWidth volume (loopFamily (V \ K) K V) ≤
      ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (8 * (T + δ) / δ)) /
        ENNReal.ofReal (Real.log 2) ^ 2 := by
  have hT0 : 0 ≤ T := dist_nonneg.trans heT
  have hr : 0 < δ / 2 := by positivity
  have hrT : δ / 2 ≤ T + δ := by linarith
  have h2r : 2 * (δ / 2) ≤ 2 * (T + δ) := by linarith
  have hrR : δ / 2 ≤ 2 * (T + δ) := by linarith
  have hzc : z ≠ a := fun h => by
    rw [h, dist_self] at hzδ
    linarith
  have hzδ' : δ ≤ ‖z - a‖ := by rwa [dist_eq_norm] at hzδ
  have heT' : ‖e - a‖ ≤ T := by rwa [dist_eq_norm] at heT
  have hlen : ENNReal.ofReal (Real.log 2) ≤
      minLength (ringMetric a (δ / 2) (2 * (T + δ))) (loopFamily (V \ K) K V) := by
    refine le_minLength fun μ hμ => ?_
    obtain ⟨γ, hγ, hA, hsep, rfl⟩ := hμ
    have hne : ∀ t, γ t ≠ a := fun t h => (hA t).2 (h ▸ ha)
    have hcov : ∀ w ∈ K, ∀ u : ℂ, ‖u‖ = 1 →
        ∃ t : ℝ, ∃ s : ℝ, 0 < s ∧ γ t = w + (s : ℂ) * u := fun w hw u hu =>
      hsep.exists_ray hbdd (fun s => (hA s).2) hw hu
    obtain ⟨u, hu, hnorm⟩ := exists_unit_norm_add hzc
    obtain ⟨b, s, hs, hγb⟩ := hcov z hz u hu
    have hb : 2 * (δ / 2) < ‖γ b - a‖ := by
      rw [hγb, hnorm s hs]
      linarith
    obtain ⟨τ, hτ, s', hs'⟩ := hsep a ha e he 0 1 (fun τ : ℝ => a + (τ : ℂ) * (e - a))
      zero_le_one (by fun_prop) (by simp) (by simp)
    have hseg : ‖γ s' - a‖ ≤ T := by
      have h1 : ‖γ s' - a‖ = |τ| * ‖e - a‖ := by
        rw [← hs']
        simp [Complex.norm_real]
      rw [h1, abs_of_nonneg hτ.1]
      calc τ * ‖e - a‖ ≤ 1 * ‖e - a‖ :=
            mul_le_mul_of_nonneg_right hτ.2 (norm_nonneg _)
        _ ≤ T := by linarith
    by_cases hin : ∀ t, δ / 2 ≤ ‖γ t - a‖
    · by_cases hout : ∀ t, ‖γ t - a‖ ≤ 2 * (T + δ)
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_)
          (two_pi_le_rhoLength hγ hr hin hout (hcov a ha))
        linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2), Real.two_le_pi]
      · push Not at hout
        obtain ⟨t₁, ht₁⟩ := hout
        exact log_two_le_rhoLength_sub hγ hr hrT le_rfl hne (a := s') (b := t₁)
          (by linarith) ht₁
    · push Not at hin
      obtain ⟨a₀, ha₀⟩ := hin
      exact log_two_le_rhoLength hγ hr h2r hne ha₀ hb
  have harea : rhoArea volume (ringMetric a (δ / 2) (2 * (T + δ))) ≤
      ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (8 * (T + δ) / δ)) := by
    refine (rhoArea_ringMetric_le a hr hrR).trans (le_of_eq ?_)
    rw [show 2 * (2 * (T + δ)) / (δ / 2) = 8 * (T + δ) / δ by field_simp; ring]
  have hfin : ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (8 * (T + δ) / δ)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hκ : ENNReal.ofReal (Real.log 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne'
  have h1 := ratio_le_extLength (m := volume) (Γ := loopFamily (V \ K) K V)
    (measurable_ringMetric a (δ / 2) (2 * (T + δ))) (harea.trans_lt hfin.lt_top)
  have h2 := le_trans (ENNReal.div_le_div (pow_le_pow_left' hlen 2) harea) h1
  unfold extWidth
  refine (ENNReal.inv_le_inv.2 h2).trans (le_of_eq ?_)
  rw [ENNReal.inv_div (Or.inl hfin) (Or.inr hκ)]

theorem extWidth_loopFamily_lt_top_of_outside_point {K V : Set ℂ} {a z e : ℂ} {T δ : ℝ}
    (hδ : 0 < δ) (hbdd : Bornology.IsBounded V) (ha : a ∈ K) (hz : z ∈ K) (hzδ : δ ≤ dist z a)
    (he : e ∉ V) (heT : dist e a ≤ T) :
    extWidth volume (loopFamily (V \ K) K V) < ⊤ := by
  refine lt_of_le_of_lt (extWidth_loopFamily_le_of_outside_point hδ hbdd ha hz hzδ he heT) ?_
  refine ENNReal.div_lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
  exact (pow_ne_zero 2 (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne')

/-! ### The critical value is not in the range domain of a restriction -/

namespace PolynomialLike

/-- **At most one critical point**: the critical points of `toFun` in `dom` coincide. -/
def UniqueCritical {d : ℕ} (f : PolynomialLike d) : Prop :=
  ∀ z ∈ f.dom, ∀ z' ∈ f.dom, deriv f.toFun z = 0 → deriv f.toFun z' = 0 → z = z'

end PolynomialLike

/-- **The Riemann–Hurwitz consequence for degree `2`**: every quadratic-like map has at most one critical
point. For a proper holomorphic map of degree `d` between simply connected domains the Riemann–Hurwitz
formula `χ(U) = d χ(V) - (number of critical points, with multiplicity)` gives `1 = 2 - (number of critical
points)`. This is a theorem of the literature (Douady–Hubbard 1985, §1) that is not proved here (node
`FD.1.4`); it is used only as a hypothesis, never as an axiom. -/
def RiemannHurwitzDegreeTwo : Prop := ∀ g : QuadraticLike, g.UniqueCritical

namespace PolynomialLike

/-- The range domain of a restriction of an iterate of `f_c` is bounded. -/
theorem isBounded_cod_of_restriction {d : ℕ} {c : ℂ} {q : ℕ} (g : PolynomialLike d)
    (hg : ∀ z ∈ g.dom, g.toFun z = (fc c)^[q] z) : Bornology.IsBounded g.cod := by
  have hcomp : IsCompact ((fc c)^[q] '' closure g.dom) :=
    g.isCompact_closure_dom.image ((continuous_fc c).iterate q)
  refine hcomp.isBounded.subset fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := g.exists_preimage hw
  exact ⟨z, subset_closure hz, (hg z hz).symm⟩

theorem deriv_toFun_eq {d : ℕ} {c : ℂ} {q : ℕ} (g : PolynomialLike d)
    (hg : ∀ z ∈ g.dom, g.toFun z = (fc c)^[q] z) {z : ℂ} (hz : z ∈ g.dom) :
    deriv g.toFun z = deriv ((fc c)^[q]) z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (g.isOpen_dom.mem_nhds hz) hg)

/-- **The critical value `c` is outside the range domain.** If `g` restricts `f_c^q`, has at most one
critical point, contains `0` in its domain, and `f_c^{q-1}(0) ≠ 0`, then `c ∉ g.cod`. A preimage `z ∈ U`
of `c` satisfies `f_c^{q-1}(z) = 0` (as `f_c(w) = c` iff `w = 0`), so it is a critical point of `f_c^q`, hence
equal to `0`, and then `f_c^{q-1}(0) = 0`. -/
theorem critical_value_not_mem_cod {d : ℕ} {c : ℂ} {q : ℕ} (g : PolynomialLike d)
    (hg : ∀ z ∈ g.dom, g.toFun z = (fc c)^[q] z) (hU : g.UniqueCritical) (h0 : (0 : ℂ) ∈ g.dom)
    (hper : (fc c)^[q - 1] 0 ≠ 0) : c ∉ g.cod := by
  intro hc
  obtain ⟨z, hz, hgz⟩ := g.exists_preimage hc
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h
      exact (hper (by simp)).elim
    · exact ⟨q - 1, by omega⟩
  have hper' : (fc c)^[m] 0 ≠ 0 := by simpa using hper
  have h1 : (fc c)^[m + 1] z = c := (hg z hz).symm.trans hgz
  have h2 : (fc c)^[m] z = 0 := by
    rw [Function.iterate_succ_apply'] at h1
    have h3 : ((fc c)^[m] z) ^ 2 = 0 := by
      have h4 : ((fc c)^[m] z) ^ 2 + c = c := h1
      linear_combination h4
    exact (pow_eq_zero_iff two_ne_zero).1 h3
  have hz' : deriv g.toFun z = 0 := by
    rw [g.deriv_toFun_eq hg hz, deriv_iterate_fc_eq_zero_iff]
    exact ⟨m, Nat.lt_succ_self m, h2⟩
  have h0' : deriv g.toFun 0 = 0 := by
    rw [g.deriv_toFun_eq hg h0, deriv_iterate_fc_eq_zero_iff]
    exact ⟨0, Nat.succ_pos m, by simp⟩
  have hzz := hU z hz 0 h0 hz' h0'
  rw [hzz] at h2
  exact hper' h2

/-- **A bound for the modulus of every such restriction**, independent of its range domain: it depends on
`c` and on the distance `δ` of a second point of the filled Julia set from `0` only. -/
theorem modulus_le_of_restriction {d : ℕ} {c : ℂ} {q : ℕ} (g : PolynomialLike d)
    (hg : ∀ z ∈ g.dom, g.toFun z = (fc c)^[q] z) (hU : g.UniqueCritical)
    (h0 : (0 : ℂ) ∈ g.filled) (hper : (fc c)^[q - 1] 0 ≠ 0) {z : ℂ} (hz : z ∈ g.filled) {δ : ℝ}
    (hδ : 0 < δ) (hzδ : δ ≤ ‖z‖) :
    g.modulus ≤ ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (8 * (‖c‖ + δ) / δ)) /
      ENNReal.ofReal (Real.log 2) ^ 2 :=
  extWidth_loopFamily_le_of_outside_point (a := 0) (e := c) hδ (g.isBounded_cod_of_restriction hg)
    h0 hz (by simpa using hzδ) (g.critical_value_not_mem_cod hg hU h0.1 hper) (by simp)

end PolynomialLike

/-- **The optimal modulus is finite from level `1` on.** If `RiemannHurwitzDegreeTwo` holds, `K` contains
`0` and a second point, and `f_c^{q-1}(0) ≠ 0`, the supremum of the moduli of the quadratic-like
restrictions of `f_c^q` with filled Julia set `K` is finite. At level `0` it is infinite
(`optimalModulus_one_eq_top`): there `q - 1 = 0` and `f_c^0(0) = 0`. -/
theorem optimalModulus_lt_top (hRH : RiemannHurwitzDegreeTwo) {c : ℂ} {q : ℕ} {K : Set ℂ}
    (h0 : (0 : ℂ) ∈ K) (hper : (fc c)^[q - 1] 0 ≠ 0) {z : ℂ} (hz : z ∈ K) (hz0 : z ≠ 0) :
    optimalModulus c q K < ⊤ := by
  have hδ : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hlt : ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (8 * (‖c‖ + ‖z‖) / ‖z‖)) /
      ENNReal.ofReal (Real.log 2) ^ 2 < ⊤ :=
    ENNReal.div_lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (pow_ne_zero 2 (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne')
  refine lt_of_le_of_lt ?_ hlt
  unfold optimalModulus
  refine iSup₂_le fun g hg => ?_
  exact PolynomialLike.modulus_le_of_restriction g hg.1 (hRH g) (by rw [hg.2]; exact h0) hper
    (by rw [hg.2]; exact hz) hδ le_rfl

namespace RenormalizationChain

/-- **Every level `k ≥ 1` of a chain has a finite optimal modulus** (assuming the Riemann–Hurwitz
consequence and `f_c^{q_k - 1}(0) ≠ 0`, which holds as soon as `0` is not periodic with period dividing
`q_k - 1`). -/
theorem optimalModulus_lt_top {c : ℂ} (hRH : RiemannHurwitzDegreeTwo) (C : RenormalizationChain c)
    {k : ℕ} (hk : (k : ℕ∞) ≤ C.len) (hper : (fc c)^[C.absPeriod k - 1] 0 ≠ 0) :
    optimalModulus c (C.absPeriod k) (C.level k).filled < ⊤ := by
  have h0 : (0 : ℂ) ∈ (C.level k).filled := C.zero_mem_filled k hk
  obtain ⟨a, ha, ha0⟩ := (C.level k).exists_filled_ne_zero h0
  exact _root_.MLC.Research.WDY.optimalModulus_lt_top hRH h0 hper ha ha0

end RenormalizationChain

/-! ### `f_c^{q-1}(0) ≠ 0` is automatic for a quadratic-like restriction with `q ≥ 2` -/

/-- A point of the fibre contributes its order of vanishing to the fibre multiplicity, as soon as the
multiplicity is not `0` (which excludes the convention of `finsum` for infinite fibres). -/
theorem analyticOrderAt_le_fiberMult {f : ℂ → ℂ} {S : Set ℂ} {w z₀ : ℂ} (hz₀ : z₀ ∈ S)
    (hfw : f z₀ = w) (hne : fiberMult f S w ≠ 0) :
    analyticOrderAt (fun x => f x - w) z₀ ≤ fiberMult f S w := by
  unfold fiberMult at hne ⊢
  set T : Set ℂ := {z | z ∈ S ∧ f z = w} with hT
  set o : ℂ → ℕ∞ := fun z => analyticOrderAt (fun x => f x - w) z with ho
  have hz : z₀ ∈ T := ⟨hz₀, hfw⟩
  have hfin : (T ∩ Function.support o).Finite := by
    have h1 := hasFiniteSupport_of_finsum_ne_zero (by rwa [finsum_mem_def] at hne)
    have h1' : (Function.support (T.indicator o)).Finite := h1
    rwa [Set.support_indicator] at h1'
  have hsplit : ∑ᶠ z ∈ T, o z = o z₀ + ∑ᶠ z ∈ T \ {z₀}, o z := by
    conv_lhs => rw [← Set.insert_sdiff_self_of_mem hz]
    exact finsum_mem_insert' o (by simp)
      (hfin.subset (Set.inter_subset_inter_left _ Set.sdiff_subset))
  rw [hsplit]
  exact le_self_add

/-- **The critical orbit does not return to `0` before the period.** A quadratic-like restriction of
`f_c^q`, `q ≥ 2`, whose domain contains `0` has `f_c^{q-1}(0) ≠ 0`. Otherwise `f_c^q - c = (f_c^{q-1})²`
vanishes to order at least `4` at `0` (`f_c^{q-1}` has a double zero there), while the fibre of a degree
`2` map over `c = g(0)` has multiplicity `2`. -/
theorem PolynomialLike.iterate_pred_zero_ne_zero {c : ℂ} {q : ℕ} (hq : 2 ≤ q) (g : QuadraticLike)
    (hg : ∀ z ∈ g.dom, g.toFun z = (fc c)^[q] z) (h0 : (0 : ℂ) ∈ g.dom) :
    (fc c)^[q - 1] 0 ≠ 0 := by
  intro hzero
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 + 1 := ⟨q - 2, by omega⟩
  have hzero' : (fc c)^[m + 1] 0 = 0 := by simpa using hzero
  have hg0 : g.toFun 0 = c := by
    rw [hg 0 h0, Function.iterate_succ_apply', hzero']
    simp [fc]
  have hc : c ∈ g.cod := hg0 ▸ g.mapsTo h0
  have hdeg : fiberMult g.toFun g.dom c = 2 := g.degree c hc
  have hA : AnalyticAt ℂ (fun x => (fc c)^[m + 1] x) 0 :=
    ((differentiable_fc c).iterate (m + 1)).analyticAt 0
  have hA2 : 2 ≤ analyticOrderAt (fun x => (fc c)^[m + 1] x) 0 := by
    have hcomp : (fun x => (fc c)^[m + 1] x) = (fc c)^[m] ∘ fc c := by
      funext x
      rw [Function.iterate_succ]
    have hF : AnalyticAt ℂ ((fc c)^[m]) (fc c 0) :=
      ((differentiable_fc c).iterate m).analyticAt _
    have hg' : AnalyticAt ℂ (fc c) 0 := (differentiable_fc c).analyticAt 0
    rw [hcomp, hF.analyticOrderAt_comp hg']
    have h1 : analyticOrderAt ((fc c)^[m]) (fc c 0) ≠ 0 := by
      rw [hF.analyticOrderAt_ne_zero, ← Function.iterate_succ_apply]
      exact hzero'
    have h2 : analyticOrderAt (fun x => fc c x - fc c 0) 0 = 2 := by
      have hf : (fun x => fc c x - fc c 0) = (· - (0 : ℂ)) ^ 2 := by
        funext x
        simp [fc]
      rw [hf, analyticOrderAt_centeredMonomial]
      rfl
    rw [h2]
    calc (2 : ℕ∞) = 1 * 2 := by norm_num
      _ ≤ _ := by
        gcongr
        exact Order.one_le_iff_ne_zero.2 h1
  have hord : 4 ≤ analyticOrderAt (fun x => g.toFun x - c) 0 := by
    have hcongr : analyticOrderAt (fun x => g.toFun x - c) 0 =
        analyticOrderAt ((fun x => (fc c)^[m + 1] x) ^ 2) 0 := by
      refine analyticOrderAt_congr ?_
      filter_upwards [g.isOpen_dom.mem_nhds h0] with x hx
      rw [hg x hx, Function.iterate_succ_apply']
      simp [fc]
    rw [hcongr, analyticOrderAt_pow hA]
    calc (4 : ℕ∞) = 2 • (2 : ℕ∞) := by norm_num
      _ ≤ 2 • analyticOrderAt (fun x => (fc c)^[m + 1] x) 0 := by gcongr
  have hle := analyticOrderAt_le_fiberMult (f := g.toFun) (S := g.dom) h0 hg0
    (by rw [hdeg]; norm_num)
  rw [hdeg] at hle
  have h42 := hord.trans hle
  norm_num at h42

/-- **The optimal modulus is finite at every level of period `q ≥ 2`**, assuming the Riemann–Hurwitz
consequence for degree `2` and a filled Julia set with `0` and a second point. -/
theorem optimalModulus_lt_top_of_two_le (hRH : RiemannHurwitzDegreeTwo) {c : ℂ} {q : ℕ}
    {K : Set ℂ} (hq : 2 ≤ q) (h0 : (0 : ℂ) ∈ K) {z : ℂ} (hz : z ∈ K) (hz0 : z ≠ 0) :
    optimalModulus c q K < ⊤ := by
  have hδ : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hlt : ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (8 * (‖c‖ + ‖z‖) / ‖z‖)) /
      ENNReal.ofReal (Real.log 2) ^ 2 < ⊤ :=
    ENNReal.div_lt_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (pow_ne_zero 2 (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne')
  refine lt_of_le_of_lt ?_ hlt
  unfold optimalModulus
  refine iSup₂_le fun g hg => ?_
  have h0g : (0 : ℂ) ∈ g.filled := by rw [hg.2]; exact h0
  exact PolynomialLike.modulus_le_of_restriction g hg.1 (hRH g) h0g
    (PolynomialLike.iterate_pred_zero_ne_zero hq g hg.1 h0g.1) (by rw [hg.2]; exact hz) hδ le_rfl

namespace RenormalizationChain

/-- **Every level `k ≥ 1` of a chain has a finite optimal modulus**, assuming the Riemann–Hurwitz
consequence for degree `2`. -/
theorem optimalModulus_lt_top_of_pos {c : ℂ} (hRH : RiemannHurwitzDegreeTwo)
    (C : RenormalizationChain c) {k : ℕ} (hk : (k : ℕ∞) ≤ C.len) (hk1 : 1 ≤ k) :
    optimalModulus c (C.absPeriod k) (C.level k).filled < ⊤ := by
  have h0 : (0 : ℂ) ∈ (C.level k).filled := C.zero_mem_filled k hk
  obtain ⟨a, ha, ha0⟩ := (C.level k).exists_filled_ne_zero h0
  have h2 : 2 ≤ C.absPeriod k :=
    (le_self_pow₀ (by norm_num : 1 ≤ 2) (by omega : k ≠ 0)).trans (C.two_pow_le_absPeriod hk)
  exact _root_.MLC.Research.WDY.optimalModulus_lt_top_of_two_le hRH h2 h0 ha ha0

end RenormalizationChain

end

end MLC.Research.WDY
