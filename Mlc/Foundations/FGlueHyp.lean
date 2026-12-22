import Mlc.Foundations.FGlueCollar
import Mlc.Foundations.FHypGap
import Mlc.Foundations.FHypGrotzsch

/-!
# Hyperbolic distance estimates in simply connected domains (register entries R206, R209)

Agent `hyp` proved the estimates of R206 and R209 for a domain `Ω` **given a disc chart**
(`MLC.Foundations.Hyp.DiscChart Ω`, a Riemann map as data). Here the chart is produced by the
Riemann mapping theorem of agent `riem` (`exists_discChart`), so the hypotheses only ask `Ω ⊊ ℂ`
to be open and simply connected. The hyperbolic distance is `Hyp.hypDistOn Ω`, the distance
`d_𝔻(φ z, φ w)` (curvature `-1`) for any disc chart `φ` (independent of the chart,
`Hyp.hypDistOn_eq`).

* **R209** (`hypDistOn_le_of_gap`): if `E ⊆ Ω` is bounded and preconnected (for example a
  continuum) and `dist(x, ℂ ∖ Ω) ≥ κ · diam E` for all `x ∈ E`, then the hyperbolic diameter of `E`
  in `Ω` is at most `C(κ) = 2 (4/κ + 1)² log 3`.
* **R206, unconditional weak form** (`hypDistOn_le_of_modulus`): for `Ω' ⊆ Ω`, `c, c' ∈ Ω'` and
  `mod(Ω ∖ Ω') ≥ μ > 0` (the repository's loop width), `d_Ω(c, c') ≤ log (2 e^{2π/μ} - 1)`. This
  combines the Riemann map with agent `new`'s transport of the modulus to the disc
  (`ConformalDiscChart.extWidth_le_disc`) and its elementary Grötzsch-type bound. It tends to `0`
  as `μ → ∞`, but only like `4π/μ`, while R206 asks for `12 e^{-2πμ}`.
* **R206, from Grötzsch's inequality** (`hypDistOn_le_of_grotzsch`): if `GrotzschBound` holds (the
  missing inequality, stated precisely below: `mod(𝔻 ∖ K) ≤ log(4/|a|)/2π` for every continuum
  `K ⊆ 𝔻` containing `0` and `a ≠ 0`, with the repository's loop width), then R206 holds as stated:
  `μ ≥ log 8/2π` gives `d_Ω(c, c') ≤ 12 e^{-2πμ}`. Conformal invariance and the Riemann map are no
  longer hypotheses; `GrotzschBound` itself is **not** proved here.
-/

namespace MLC.Foundations.Glue

open Set Metric MeasureTheory Real MLC.Research

/-- **Disc charts from the Riemann mapping theorem.** A simply connected open `Ω ⊊ ℂ` has a
disc chart `φ` (in the sense of agent `hyp`) with `φ c = 0`, which is at the same time a
`ConformalDiscChart` (in the sense of agent `new`) with the same map and inverse. -/
theorem exists_discChart {Ω : Set ℂ} (hΩ : IsOpen Ω) (hsc : IsSimplyConnected Ω) (hne : Ω ≠ univ)
    {c : ℂ} (hc : c ∈ Ω) :
    ∃ φ : Hyp.DiscChart Ω, φ c = 0 ∧ New.ConformalDiscChart Ω φ φ.invFun := by
  obtain ⟨f, g, hcc, hf0, -, hgd, -, -⟩ := exists_conformalDiscChart hΩ hsc hne hc
  refine ⟨{ toFun := f
            invFun := g
            isOpen := hΩ
            differentiableOn := hcc.differentiableOn
            differentiableOn_inv := hgd
            mapsTo := hcc.mapsTo
            mapsTo_inv := hcc.mapsTo_inv
            left_inv := fun z hz => hcc.left_inv z hz
            right_inv := fun w hw => hcc.right_inv w hw }, hf0, hcc⟩

/-- A simply connected open `Ω ⊊ ℂ` has a disc chart. -/
theorem nonempty_discChart {Ω : Set ℂ} (hΩ : IsOpen Ω) (hsc : IsSimplyConnected Ω)
    (hne : Ω ≠ univ) (hne' : Ω.Nonempty) : Nonempty (Hyp.DiscChart Ω) := by
  obtain ⟨c, hc⟩ := hne'
  obtain ⟨φ, -, -⟩ := exists_discChart hΩ hsc hne hc
  exact ⟨φ⟩

/-- **Register entry R209: a definite gap gives a definite hyperbolic diameter.** Let `Ω ⊊ ℂ` be
open and simply connected, and `E ⊆ Ω` bounded and preconnected with
`dist(x, ℂ ∖ Ω) ≥ κ · diam E` for every `x ∈ E`, `κ > 0`. Then
`d_Ω(z, w) ≤ 2 (4/κ + 1)² log 3` for all `z, w ∈ E`. -/
theorem hypDistOn_le_of_gap {Ω E : Set ℂ} (hΩ : IsOpen Ω) (hsc : IsSimplyConnected Ω)
    (hne : Ω ≠ univ) (hEΩ : E ⊆ Ω) (hE : IsPreconnected E) (hEb : Bornology.IsBounded E)
    {κ : ℝ} (hκ : 0 < κ) (hgap : ∀ x ∈ E, κ * Metric.diam E ≤ Metric.infDist x Ωᶜ) {z w : ℂ}
    (hz : z ∈ E) (hw : w ∈ E) :
    Hyp.hypDistOn Ω z w ≤ 2 * (4 / κ + 1) ^ 2 * Real.log 3 := by
  obtain ⟨φ, -, -⟩ := exists_discChart hΩ hsc hne (hEΩ hz)
  rw [Hyp.hypDistOn_eq φ (hEΩ hz) (hEΩ hw)]
  exact Hyp.dist_le_of_gap φ hE hEb hκ (fun x hx => Hyp.ball_subset_of_infDist (hgap x hx)) hz hw

/-- `log((1 + r)/(1 - r))` is monotone on `[0, 1)`. -/
theorem log_one_add_div_one_sub_mono {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    Real.log ((1 + r) / (1 - r)) ≤ Real.log ((1 + s) / (1 - s)) := by
  have h1 : 0 < 1 - s := by linarith
  have h2 : 0 < 1 - r := by linarith
  apply Real.log_le_log (div_pos (by linarith) h2)
  rw [div_le_div_iff₀ h2 h1]
  nlinarith

/-- **R206, unconditional weak form.** Let `Ω ⊊ ℂ` be open and simply connected, `Ω' ⊆ Ω`,
`c, c' ∈ Ω'`, and `mod(Ω ∖ Ω') ≥ μ > 0` (extremal width of the `C¹` loops of `Ω ∖ Ω'` separating
`Ω'` from `ℂ ∖ Ω`). Then `d_Ω(c, c') ≤ log (2 e^{2π/μ} - 1)`. -/
theorem hypDistOn_le_of_modulus {Ω Ω' : Set ℂ} (hΩ : IsOpen Ω) (hsc : IsSimplyConnected Ω)
    (hne : Ω ≠ univ) (hΩ' : Ω' ⊆ Ω) {c c' : ℂ} (hc : c ∈ Ω') (hc' : c' ∈ Ω') {μ : ℝ}
    (hμ : 0 < μ) (hmod : ENNReal.ofReal μ ≤ extWidth volume (loopFamily (Ω \ Ω') Ω' Ω)) :
    Hyp.hypDistOn Ω c c' ≤ Real.log (2 * Real.exp (2 * π / μ) - 1) := by
  obtain ⟨φ, hφ0, hcc⟩ := exists_discChart hΩ hsc hne (hΩ' hc)
  rw [Hyp.hypDistOn_eq φ (hΩ' hc) (hΩ' hc')]
  have hb := hcc.norm_le_of_modulus_ge hΩ' hc hφ0 hμ hmod c' hc'
  have hd : φ.dist c c' = Hyp.hypDist 0 (φ c') := by
    rw [Hyp.DiscChart.dist, hφ0]
  rw [hd, Hyp.hypDist_zero_left (φ.norm_lt_one (hΩ' hc'))]
  set e := Real.exp (-(2 * π / μ)) with he
  have hepos : 0 < e := Real.exp_pos _
  have hmono := log_one_add_div_one_sub_mono (norm_nonneg (φ c')) hb (by linarith)
  refine hmono.trans (le_of_eq ?_)
  congr 1
  have hinv : Real.exp (2 * π / μ) = e⁻¹ := by rw [he, Real.exp_neg, inv_inv]
  rw [hinv, sub_sub_cancel, show (1 : ℝ) + (1 - e) = 2 - e by ring, sub_div,
    div_self hepos.ne', div_eq_mul_inv]

/-- **The missing inequality of R206 (Grötzsch's modulus theorem in the disc, repository form).**
For every continuum `K ⊆ 𝔻` (compact and connected) containing `0` and a point `a ≠ 0`, the
extremal width of the `C¹` loops of `𝔻 ∖ K` separating `K` from `ℂ ∖ 𝔻` is at most
`log(4/|a|)/2π`. Classically `mod(𝔻 ∖ K) ≤ μ_G(|a|) < log(4/|a|)/2π` (Lehto–Virtanen II.(2.10),
Ahlfors, *Conformal invariants*, 4-11, 4-12), by circular symmetrization; together with the
comparison of the repository's loop width with the classical modulus (`W ≤ mod`) it gives this
statement. It is **not** proved in this library; agent `new` proved the weaker
`W ≤ 2π / log(1/(1 - |a|))` (`New.extWidth_loopFamily_le_of_mem`), used in
`hypDistOn_le_of_modulus`. -/
def GrotzschBound : Prop :=
  ∀ K : Set ℂ, K ⊆ ball 0 1 → IsCompact K → IsConnected K → (0 : ℂ) ∈ K → ∀ a ∈ K, a ≠ 0 →
    extWidth volume (loopFamily (ball 0 1 \ K) K (ball 0 1)) ≤
      ENNReal.ofReal (Real.log (4 / ‖a‖) / (2 * π))

/-- **R206 from Grötzsch's inequality.** Assume `GrotzschBound`. Let `Ω ⊊ ℂ` be open and simply
connected, `Ω' ⊆ Ω` open and connected (for example a Jordan disc), `c, c' ∈ Ω'`, and
`mod(Ω ∖ Ω') ≥ μ ≥ log 8/2π`. Then `d_Ω(c, c') ≤ 12 e^{-2πμ}`. -/
theorem hypDistOn_le_of_grotzsch (hG : GrotzschBound) {Ω Ω' : Set ℂ} (hΩ : IsOpen Ω)
    (hsc : IsSimplyConnected Ω) (hne : Ω ≠ univ) (hΩ' : Ω' ⊆ Ω) (hΩ'o : IsOpen Ω')
    (hconn : IsConnected Ω') {c c' : ℂ} (hc : c ∈ Ω') (hc' : c' ∈ Ω') {μ : ℝ}
    (hbig : Real.log 8 / (2 * π) ≤ μ)
    (hmod : ENNReal.ofReal μ ≤ extWidth volume (loopFamily (Ω \ Ω') Ω' Ω)) :
    Hyp.hypDistOn Ω c c' ≤ 12 * Real.exp (-(2 * π * μ)) := by
  obtain ⟨φ, hφ0, hcc⟩ := exists_discChart hΩ hsc hne (hΩ' hc)
  rw [Hyp.hypDistOn_eq φ (hΩ' hc) (hΩ' hc')]
  by_cases h0 : φ c' = 0
  · have : c = c' := hcc.injOn (hΩ' hc) (hΩ' hc') (by rw [hφ0, h0])
    subst this
    rw [Hyp.DiscChart.dist_self]
    positivity
  have hr : 0 < ‖φ c'‖ := norm_pos_iff.2 h0
  -- a continuum of `Ω'` through `c` and `c'`: the trace of a path
  have hj : JoinedIn Ω' c c' :=
    (hΩ'o.isConnected_iff_isPathConnected.1 hconn).joinedIn c hc c' hc'
  set L := range hj.somePath with hL
  have hLsub : L ⊆ Ω' := by rintro _ ⟨t, rfl⟩; exact hj.somePath_mem t
  set K := (φ : ℂ → ℂ) '' L with hK
  have hKsub : K ⊆ ball 0 1 := image_subset_iff.2 fun z hz => φ.mapsTo (hΩ' (hLsub hz))
  have hcL : c ∈ L := ⟨0, hj.somePath.source⟩
  have hc'L : c' ∈ L := ⟨1, hj.somePath.target⟩
  have hφL : ContinuousOn φ L := hcc.continuousOn.mono (hLsub.trans hΩ')
  have hKc : IsCompact K := (isCompact_range hj.somePath.continuous).image_of_continuousOn hφL
  have hKconn : IsConnected K := (isConnected_range hj.somePath.continuous).image _ hφL
  have hmonoK : extWidth volume (loopFamily (ball 0 1 \ (φ : ℂ → ℂ) '' Ω') ((φ : ℂ → ℂ) '' Ω')
      (ball 0 1)) ≤ extWidth volume (loopFamily (ball 0 1 \ K) K (ball 0 1)) :=
    extWidth_mono (loopFamily_mono (sdiff_subset_sdiff_right (image_mono hLsub)) (image_mono hLsub)
      subset_rfl)
  have hw := ((hmod.trans (hcc.extWidth_le_disc hΩ')).trans hmonoK).trans
    (hG K hKsub hKc hKconn ⟨c, hcL, hφ0⟩ (φ c') ⟨c', hc'L, rfl⟩ h0)
  have hμpos : 0 < μ := lt_of_lt_of_le (by
    have : 0 < Real.log 8 := Real.log_pos (by norm_num)
    positivity) hbig
  have hμ : μ ≤ Real.log (4 / ‖φ c'‖) / (2 * π) := by
    rcases (ENNReal.ofReal_le_ofReal_iff').1 hw with h | h
    · exact h
    · exact absurd h (not_le.2 hμpos)
  exact Hyp.dist_le_of_grotzsch φ hφ0 hr hμ hbig

end MLC.Foundations.Glue
