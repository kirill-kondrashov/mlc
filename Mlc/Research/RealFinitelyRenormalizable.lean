import Mlc.Research.RealCycleGraph
import Mlc.Research.RealCoreMap
import Mlc.Research.CycleSeparation

/-!
# Lemma T at every finitely renormalizable real parameter

Let `x ∈ M` be real. `RestrictiveInterval x i b`: the map `f^i` sends `[-b, b]` into itself and its ends to one of its ends, and the images of the open interval under
`f^0, …, f^{i-1}` are disjoint. `x` is finitely renormalizable (`RealFinitelyRenormalizable`) if the periods `i` of such intervals are bounded. Then Lemma T holds at `x`.

* `RestrictiveInterval.strictMonoOn_or`: `f^i` is strictly monotone on `[0, b]`.
* `lt_of_monotoneOn`, `gt_of_monotoneOn`: an increasing map with only repelling fixed points on an interval with a fixed end moves all the points away from the other end.
* **`exists_coreMap`**: let `p` be the largest period, all cycles repelling, and let the critical orbit not fall on a cycle. Then `±f^p` is a `CoreMap` on `[-b, b]`.
* `exists_cut`: for `j ≥ 1` some point between `0` and `f^j(0)` falls on the graph. Otherwise the points that are not cut from `0` form a restrictive interval of a larger period.
* **`nonempty_parameterRealization_of_real_finitely_renormalizable`**: Lemma T. The graph is all rays at the cycle of the fixed point `α` of `f^p` and at one or two more cycles.
* **`nonempty_parameterRealization_of_realFinitelyRenormalizable`**: the same without the hypothesis on the cycles.

Step E6 of section 9 of `docs/plans/preperiodic_rays.md`; the proof on paper is in section 8 there. No quadratic-like map and no straightening is used; that
the definition on intervals agrees with the one by quadratic-like maps is classical and is not proved here. The statement is a part of the theorem of Yoccoz.
-/

open Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

variable {x a b : ℝ} {p : ℕ}

/-! ## Restrictive intervals -/

/-- **`[-b, b]` is a restrictive interval of the period `i`**: `f^i` sends it into itself and its ends to one of its ends, and the images of the open interval under
`f^0, …, f^{i-1}` are disjoint. -/
def RestrictiveInterval (x : ℝ) (i : ℕ) (b : ℝ) : Prop :=
  0 < b ∧ |(rq x)^[i] b| = b ∧ MapsTo (rq x)^[i] (Icc (-b) b) (Icc (-b) b) ∧
    ∀ k l, k < l → l < i → Disjoint ((rq x)^[k] '' Ioo (-b) b) ((rq x)^[l] '' Ioo (-b) b)

/-- **`x` is finitely renormalizable on the real line**: the periods of the restrictive intervals are bounded. -/
def RealFinitelyRenormalizable (x : ℝ) : Prop := ∃ N, ∀ i b, RestrictiveInterval x i b → i ≤ N

/-- The interval between the fixed point `β` and `-β` has the period `1`. -/
lemma restrictiveInterval_one (hx : x ∈ Icc (-2 : ℝ) (1 / 4)) : ∃ b, RestrictiveInterval x 1 b := by
  have h0 := Real.sqrt_nonneg (1 - 4 * x)
  have h1 := Real.sq_sqrt (show 0 ≤ 1 - 4 * x by linarith [hx.2])
  have h2 : Real.sqrt (1 - 4 * x) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [hx.1]⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (1 + Real.sqrt (1 - 4 * x)) / 2 := ⟨_, rfl⟩
  have e : b ^ 2 + x = b := by rw [hb]; linarith
  have hb0 : 0 < b := by linarith
  refine ⟨b, hb0, by rw [Function.iterate_one, rq, e, abs_of_pos hb0], fun t ht => ?_, fun k l h3 h4 => by omega⟩
  rw [Function.iterate_one, rq]
  have h3 : t ^ 2 ≤ b ^ 2 := sq_le_sq' ht.1 ht.2
  exact ⟨by nlinarith [sq_nonneg t], by linarith⟩

lemma rq_strictMonoOn (x : ℝ) : StrictMonoOn (rq x) (Ici 0) := fun s hs t _ hst => by
  have : (0 : ℝ) ≤ s := hs
  simp only [rq]; nlinarith

lemma rq_strictAntiOn (x : ℝ) : StrictAntiOn (rq x) (Iic 0) := fun s _ t ht hst => by
  have : t ≤ (0 : ℝ) := ht
  simp only [rq]; nlinarith

lemma iterate_rq_neg (x t : ℝ) {n : ℕ} (hn : 1 ≤ n) : (rq x)^[n] (-t) = (rq x)^[n] t := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rq_neg]

/-- Only finitely many points fall on a given point after `n` steps. -/
lemma finite_iterate_eq (x b : ℝ) (n : ℕ) : {t | (rq x)^[n] t = b}.Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : {t | (rq x)^[n + 1] t = b} = rq x ⁻¹' {t | (rq x)^[n] t = b} := by ext t; simp [Function.iterate_succ_apply]
    rw [this]
    refine ih.preimage' fun s _ => ((finite_singleton (Real.sqrt (s - x))).union (finite_singleton (-Real.sqrt (s - x)))).subset fun t ht => ?_
    have h1 : t ^ 2 + x = s := ht
    have h2 : t ^ 2 = Real.sqrt (s - x) ^ 2 := by rw [Real.sq_sqrt (by nlinarith [sq_nonneg t])]; linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h2

namespace RestrictiveInterval

variable (h : RestrictiveInterval x p b)
include h

/-- The images of the open interval do not contain `0`. -/
lemma ne_zero {k : ℕ} (hk : 1 ≤ k) (hkp : k < p) {t : ℝ} (ht : t ∈ Ioo (-b) b) : (rq x)^[k] t ≠ 0 := fun e =>
  Set.disjoint_left.1 (h.2.2.2 0 k hk hkp) ⟨0, ⟨by linarith [h.1], h.1⟩, rfl⟩ ⟨t, ht, e⟩

/-- The critical orbit is not in the open interval at the times `1, …, p - 1`. -/
lemma ne_time {k : ℕ} (hk : 1 ≤ k) (hkp : k < p) : (rq x)^[k] 0 ∉ Ioo (-b) b := fun hI =>
  Set.disjoint_left.1 (h.2.2.2 0 k hk hkp) ⟨_, hI, rfl⟩ ⟨0, ⟨by linarith [h.1], h.1⟩, rfl⟩

/-- The images of the closed right half are on one side of `0`. -/
lemma image_side {k : ℕ} (hk : 1 ≤ k) (hkp : k < p) : (∀ t ∈ Icc 0 b, 0 ≤ (rq x)^[k] t) ∨ ∀ t ∈ Icc 0 b, (rq x)^[k] t ≤ 0 := by
  have hb := h.1
  have hc := (continuous_rq x).iterate k
  have key : ∀ t ∈ Icc 0 b, (rq x)^[k] t ≠ 0 → (0 : ℝ) ∉ uIcc ((rq x)^[k] 0) ((rq x)^[k] t) := fun t ht hne h0 => by
    obtain ⟨s, hs, e⟩ := uIcc_subset_image hc 0 t h0
    rw [uIcc_of_le ht.1] at hs
    have h1 : s ≠ t := fun e1 => hne (e1 ▸ e)
    exact h.ne_zero hk hkp ⟨by linarith [hs.1], (lt_of_le_of_ne hs.2 h1).trans_le ht.2⟩ e
  rcases lt_or_gt_of_ne (h.ne_zero hk hkp (t := 0) ⟨by linarith, hb⟩) with h1 | h1
  · refine Or.inr fun t ht => ?_
    by_contra h2
    exact key t ht (not_le.1 h2).ne' (mem_uIcc.2 (Or.inl ⟨h1.le, (not_le.1 h2).le⟩))
  · refine Or.inl fun t ht => ?_
    by_contra h2
    exact key t ht (not_le.1 h2).ne (mem_uIcc.2 (Or.inr ⟨(not_le.1 h2).le, h1.le⟩))

/-- **`f^k` is strictly monotone on `[0, b]`**, for `k` at most the period. -/
lemma strictMonoOn_or {k : ℕ} (hk : k ≤ p) : StrictMonoOn (rq x)^[k] (Icc 0 b) ∨ StrictAntiOn (rq x)^[k] (Icc 0 b) := by
  induction k with
  | zero => exact Or.inl strictMonoOn_id
  | succ k ih =>
    rw [Function.iterate_succ']
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact Or.inl ((rq_strictMonoOn x).mono fun t ht => ht.1)
    rcases ih (by omega), h.image_side hk0 (by omega) with ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl ((rq_strictMonoOn x).comp h1 h2)
    · exact Or.inr ((rq_strictAntiOn x).comp_strictMonoOn h1 h2)
    · exact Or.inr ((rq_strictMonoOn x).comp_strictAntiOn h1 h2)
    · exact Or.inl ((rq_strictAntiOn x).comp h1 h2)

/-- `f^k` takes a value of the interval only at `±t`. -/
lemma abs_eq {k : ℕ} (hk : k ≤ p) {s t : ℝ} (hs : |s| ≤ b) (ht : |t| ≤ b) (hk1 : 1 ≤ k) (e : (rq x)^[k] s = (rq x)^[k] t) : |s| = |t| := by
  have habs : ∀ r, (rq x)^[k] |r| = (rq x)^[k] r := fun r => by
    rcases abs_choice r with e | e <;> rw [e]
    exact iterate_rq_neg x r hk1
  have hinj : InjOn (rq x)^[k] (Icc 0 b) := (h.strictMonoOn_or hk).elim StrictMonoOn.injOn StrictAntiOn.injOn
  exact hinj ⟨abs_nonneg _, hs⟩ ⟨abs_nonneg _, ht⟩ (by rw [habs, habs, e])

end RestrictiveInterval

/-! ## Increasing maps with repelling fixed points -/

/-- **An increasing map with a fixed right end `r`, all of whose fixed points are repelling, moves the points of `[s, r)` down.** -/
lemma lt_of_monotoneOn {h : ℝ → ℝ} (hc : Continuous h) {s r : ℝ} (hsr : s < r) (hm : MonotoneOn h (Icc s r)) (hr : h r = r)
    (hrep : ∀ q ∈ Icc s r, h q = q → ∃ d, HasDerivAt h d q ∧ 1 < |d|) : h s < s := by
  by_contra hcon
  -- a point that goes up
  obtain ⟨s', hs', hup⟩ : ∃ s' ∈ Ico s r, s' < h s' := by
    rcases (not_lt.1 hcon).lt_or_eq with e | e
    · exact ⟨s, ⟨le_rfl, hsr⟩, e⟩
    obtain ⟨d, hd, hd1⟩ := hrep s ⟨le_rfl, hsr.le⟩ e.symm
    have h1 : Tendsto (slope h s) (𝓝[>] s) (𝓝 d) := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun t ht => (ne_of_gt ht : t ≠ s))
    have h2 : ∀ᶠ t in 𝓝[>] s, t ∈ Ioo s r := Ioo_mem_nhdsGT hsr
    have h3 : 0 ≤ d := ge_of_tendsto h1 (h2.mono fun t ht => by
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.2 (hm ⟨le_rfl, hsr.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le)) (by linarith [ht.1]))
    rw [abs_of_nonneg h3] at hd1
    obtain ⟨t, h4, h5⟩ := ((h1.eventually (lt_mem_nhds hd1)).and h2).exists
    rw [slope_def_field, lt_div_iff₀ (by linarith [h5.1])] at h4
    exact ⟨t, ⟨h5.1.le, h5.2⟩, by linarith⟩
  -- the first point that does not go up
  set A : Set ℝ := {t | t ∈ Icc s' r ∧ h t ≤ t} with hA
  have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_le hc continuous_id)
  have hAne : A.Nonempty := ⟨r, ⟨hs'.2.le, le_rfl⟩, hr.le⟩
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hAc.sInf_mem hAne
  set q := sInf A with hq
  have hlt : ∀ t, s' ≤ t → t < q → t < h t := fun t h1 h2 => by
    by_contra h3
    exact absurd (csInf_le hAc.bddBelow ⟨⟨h1, h2.le.trans hq2⟩, not_lt.1 h3⟩) (not_le.2 h2)
  have hsq : s' < q := lt_of_le_of_ne hq1 fun e => by rw [← e] at hq3; linarith
  have hev : ∀ᶠ t in 𝓝[<] q, t ∈ Ioo s' q := Ioo_mem_nhdsLT hsq
  have hfix : h q = q := le_antisymm hq3 (le_of_tendsto_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hev.mono fun t ht => (hlt t ht.1.le ht.2).le))
  obtain ⟨d, hd, hd1⟩ := hrep q ⟨hs'.1.trans hq1, hq2⟩ hfix
  have h1 : Tendsto (slope h q) (𝓝[<] q) (𝓝 d) := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun t ht => (ne_of_lt ht : t ≠ q))
  have h2 : 0 ≤ d := ge_of_tendsto h1 (hev.mono fun t ht => by
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.2 (hm ⟨hs'.1.trans ht.1.le, ht.2.le.trans hq2⟩ ⟨hs'.1.trans hq1, hq2⟩ ht.2.le)) (by linarith [ht.2]))
  have h3 : d ≤ 1 := le_of_tendsto h1 (hev.mono fun t ht => by
    rw [slope_def_field, div_le_one_of_neg (by linarith [ht.2])]
    linarith [hlt t ht.1.le ht.2])
  rw [abs_of_nonneg h2] at hd1
  linarith

/-- The same with a fixed left end: the points move up. -/
lemma gt_of_monotoneOn {h : ℝ → ℝ} (hc : Continuous h) {l s : ℝ} (hls : l < s) (hm : MonotoneOn h (Icc l s)) (hl : h l = l)
    (hrep : ∀ q ∈ Icc l s, h q = q → ∃ d, HasDerivAt h d q ∧ 1 < |d|) : s < h s := by
  have := lt_of_monotoneOn (h := fun t => -h (-t)) (s := -s) (r := -l) (by fun_prop) (by linarith)
    (fun t ht u hu htu => neg_le_neg (hm ⟨by linarith [hu.2], by linarith [hu.1]⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith)))
    (by simp [hl]) fun q hq e => by
      obtain ⟨d, hd, hd1⟩ := hrep (-q) ⟨by linarith [hq.2], by linarith [hq.1]⟩ (by linarith)
      refine ⟨d, ?_, hd1⟩
      have h1 : HasDerivAt (fun t => -h (-t)) _ q := (hd.comp q (hasDerivAt_neg q)).neg
      exact h1.congr_deriv (by ring)
  simp only [neg_neg] at this
  linarith

/-- **The inverse of a strictly increasing map of an interval**, extended to an increasing continuous map of the line. -/
lemma exists_inverse {G : ℝ → ℝ} (hc : Continuous G) {l r : ℝ} (hlr : l ≤ r) (hm : StrictMonoOn G (Icc l r)) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ StrictMono ψ ∧ ∀ t ∈ Icc (G l) (G r), ψ t ∈ Icc l r ∧ G (ψ t) = t := by
  set π : ℝ → ℝ := fun t => max l (min t r) with hπ
  have hπm : ∀ t, π t ∈ Icc l r := fun t => ⟨le_max_left _ _, max_le hlr (min_le_right _ _)⟩
  have hπe : ∀ t ∈ Icc l r, π t = t := fun t ht => by simp only [hπ]; rw [min_eq_left ht.2, max_eq_right ht.1]
  set H : ℝ → ℝ := fun t => G (π t) + (t - π t) with hH
  have hHc : Continuous H := by simp only [hH, hπ]; fun_prop
  have hHe : ∀ t ∈ Icc l r, H t = G t := fun t ht => by simp only [hH]; rw [hπe t ht]; ring
  have hHm : StrictMono H := fun s t hst => by
    have h1 : π s ≤ π t := max_le_max le_rfl (min_le_min hst.le le_rfl)
    have h2 : s - π s ≤ t - π t := by
      simp only [hπ]
      rcases le_total s r with a1 | a1 <;> rcases le_total t r with a2 | a2 <;> rcases le_total l s with a3 | a3 <;> rcases le_total l t with a4 | a4 <;>
        simp only [min_eq_left a1, min_eq_right a1, min_eq_left a2, min_eq_right a2, max_eq_right hlr, max_eq_left a3, max_eq_right a3, max_eq_left a4,
          max_eq_right a4] <;> linarith
    rcases h1.lt_or_eq with e | e
    · have := hm (hπm s) (hπm t) e
      simp only [hH]; linarith
    · simp only [hH]; rw [e] at *; linarith
  have hHs : Function.Surjective H := fun y => by
    rcases le_total y (G l) with h1 | h1
    · refine ⟨l + (y - G l), ?_⟩
      have : π (l + (y - G l)) = l := by simp only [hπ]; exact max_eq_left ((min_le_left _ _).trans (by linarith))
      simp only [hH]; rw [this]; ring
    rcases le_total y (G r) with h2 | h2
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc hlr hc.continuousOn ⟨h1, h2⟩
      exact ⟨t, by rw [hHe t ht, e]⟩
    · refine ⟨r + (y - G r), ?_⟩
      have : π (r + (y - G r)) = r := by simp only [hπ]; rw [min_eq_right (by linarith), max_eq_right hlr]
      simp only [hH]; rw [this]; ring
  set E := hHm.orderIsoOfSurjective H hHs with hE
  have hEH : ∀ t, H (E.symm t) = t := fun t => E.apply_symm_apply t
  refine ⟨E.symm, E.symm.continuous, E.symm.strictMono, fun t ht => ?_⟩
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc hlr hc.continuousOn ht
  have : E.symm t = s := hHm.injective (by rw [hEH, hHe s hs, e])
  rw [this]
  exact ⟨hs, e⟩

/-! ## The derivatives on the line -/

/-- The derivative of `f^n` at a real cycle, on the line. -/
lemma AllCyclesRepelling.exists_hasDerivAt (hrep : AllCyclesRepelling (x : ℂ)) {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : (rq x)^[n] t = t) :
    ∃ d, HasDerivAt (rq x)^[n] d t ∧ 1 < |d| := by
  have h1 := hrep n hn (t : ℂ) (by rw [iterate_fc_ofReal, ht])
  have hD : Differentiable ℝ (rq x)^[n] := Differentiable.iterate (by unfold rq; fun_prop) n
  have hdC : DifferentiableAt ℂ ((fc (x : ℂ))^[n]) (t : ℂ) := differentiableAt_of_deriv_ne_zero fun e => by rw [e, norm_zero] at h1; linarith
  refine ⟨_, (hD t).hasDerivAt, ?_⟩
  have h2 : HasDerivAt (fun s : ℝ => ((rq x)^[n] s : ℂ)) (deriv ((fc (x : ℂ))^[n]) (t : ℂ)) t := by
    have := hdC.hasDerivAt.comp_ofReal
    simpa only [iterate_fc_ofReal] using this
  rwa [h2.unique (hD t).hasDerivAt.ofReal_comp, Complex.norm_real, Real.norm_eq_abs] at h1

/-! ## The core of the last renormalization -/

/-- `ε f^p` has the orbits `ε f^{pn}`. -/
lemma iterate_sign {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hp : 1 ≤ p) (n : ℕ) (t : ℝ) :
    (rq x)^[p * n] (ε * t) = ε * (fun s => ε * (rq x)^[p] s)^[n] t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    rcases hε with rfl | rfl
    · simp
    · rw [show (-1 : ℝ) * t = -t by ring, iterate_rq_neg x t hp]; ring

/-- **The map `±f^p` on the last restrictive interval has a core**, if all cycles are repelling and the critical orbit does not fall on a cycle. -/
theorem exists_coreMap (hp : 1 ≤ p) (h : RestrictiveInterval x p b) (hmax : ∀ i b', p < i → ¬ RestrictiveInterval x i b') (hrep : AllCyclesRepelling (x : ℂ))
    (hfall : ∀ n m, 1 ≤ m → (rq x)^[m] ((rq x)^[n] 0) ≠ (rq x)^[n] 0) :
    ∃ ε a ψ, (ε = 1 ∨ ε = -1) ∧ CoreMap (fun t => ε * (rq x)^[p] t) ψ a b := by
  have hb := h.1
  -- the sign
  obtain ⟨ε, hε, hmono⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ StrictMonoOn (fun t => ε * (rq x)^[p] t) (Icc 0 b) := by
    rcases h.strictMonoOn_or le_rfl with h1 | h1
    · exact ⟨1, Or.inl rfl, fun s hs t ht hst => by simpa using h1 hs ht hst⟩
    · exact ⟨-1, Or.inr rfl, fun s hs t ht hst => by simpa using h1 hs ht hst⟩
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεa : ∀ t, |ε * t| = |t| := fun t => by rcases hε with rfl | rfl <;> simp
  have hit := fun n t => iterate_sign (x := x) hε hp n t
  set g : ℝ → ℝ := fun t => ε * (rq x)^[p] t with hg
  have hcont : Continuous g := continuous_const.mul ((continuous_rq x).iterate p)
  have heven : ∀ t, g (-t) = g t := fun t => by simp only [hg]; rw [iterate_rq_neg x t hp]
  have hmaps : ∀ t ∈ Icc (-b) b, g t ∈ Icc (-b) b := fun t ht => abs_le.1 (by simp only [hg]; rw [hεa]; exact abs_le.2 (h.2.2.1 ht))
  have hanti : StrictAntiOn g (Icc (-b) 0) := fun s hs t ht hst => by
    rw [← heven s, ← heven t]
    exact hmono ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
  have hgb : g b = b := by
    have h1 : |g b| = b := by simp only [hg]; rw [hεa]; exact h.2.1
    rcases abs_choice (g b) with e | e
    · rw [← e, h1]
    · have h2 := hmono (left_mem_Icc.2 hb.le) (right_mem_Icc.2 hb.le) hb
      have h3 := (hmaps 0 ⟨by linarith, hb.le⟩).1
      have h2' : g 0 < g b := h2
      linarith
  -- the critical orbit of `g`
  have hfallg : ∀ n m, 1 ≤ m → g^[m] (g^[n] 0) ≠ g^[n] 0 := fun n m hm e => by
    refine hfall (p * n) (p * m) (Nat.mul_pos hp hm) ?_
    have h1 := hit n 0
    rw [mul_zero] at h1
    rw [h1, hit, e]
  -- the fixed points of the iterates are repelling
  have hrepg : ∀ n, 1 ≤ n → ∀ t, g^[n] t = t → ∃ d, HasDerivAt g^[n] d t ∧ 1 < |d| := fun n hn t ht => by
    obtain ⟨d, hd, hd1⟩ := hrep.exists_hasDerivAt (Nat.mul_pos hp hn) (t := ε * t) (by rw [hit, ht])
    refine ⟨d, ?_, hd1⟩
    have h1 : HasDerivAt (fun s => ε * (rq x)^[p * n] (ε * s)) _ t := (hd.comp t ((hasDerivAt_id t).const_mul ε)).const_mul ε
    have e1 : (fun s => ε * (rq x)^[p * n] (ε * s)) = g^[n] := funext fun s => by rw [hit, ← mul_assoc, hε2, one_mul]
    rw [e1] at h1
    exact h1.congr_deriv (by linear_combination d * hε2)
  have hlt : ∀ t, 0 ≤ t → t < b → g t < t := fun t h0 h1 =>
    lt_of_monotoneOn hcont h1 (hmono.monotoneOn.mono (Icc_subset_Icc_left h0)) hgb fun q _ e => hrepg 1 le_rfl q e
  have hg0 : g 0 < 0 := hlt 0 le_rfl hb
  -- the fixed point
  obtain ⟨a, ha0, hab, hfix⟩ : ∃ a, 0 < a ∧ a < b ∧ g (-a) = -a := by
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc' (show -b ≤ 0 by linarith) (hcont.sub continuous_id).continuousOn
      (show (0 : ℝ) ∈ Icc (g 0 - id 0) (g (-b) - id (-b)) by rw [heven, hgb]; simp only [id]; constructor <;> linarith)
    have e' : g t - t = 0 := e
    refine ⟨-t, ?_, ?_, by rw [neg_neg]; linarith⟩
    · rcases ht.2.lt_or_eq with h1 | h1
      · linarith
      · rw [h1] at e'; linarith
    · rcases ht.1.lt_or_eq with h1 | h1
      · linarith
      · rw [← h1, heven, hgb] at e'; linarith
  have hga : g a = -a := by rw [← heven, hfix]
  have hbot : -b ≤ g 0 := (hmaps 0 ⟨by linarith, hb.le⟩).1
  have hlow : g 0 < -a := by rw [← hga]; exact hmono ⟨le_rfl, hb.le⟩ ⟨ha0.le, hab.le⟩ ha0
  have hbeta : g (g 0) < b := by
    refine lt_of_le_of_ne (hmaps _ ⟨hbot, by linarith⟩).2 fun e => hfallg 2 1 le_rfl ?_
    show g (g (g 0)) = g (g 0)
    rw [e, hgb]
  have hsqm : StrictMonoOn (g ∘ g) (Icc (-a) 0) := fun s hs t ht hst => by
    have h1 : g t < g s := hanti ⟨by linarith [hs.1], hs.2⟩ ⟨by linarith [ht.1], ht.2⟩ hst
    have h2 : ∀ u ∈ Icc (-a) 0, g u ∈ Icc (-b) 0 := fun u hu => by
      refine ⟨(hmaps u ⟨by linarith [hu.1], by linarith [hu.2]⟩).1, ?_⟩
      have := hanti.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [hu.1], hu.2⟩ hu.1
      linarith
    exact hanti (h2 t ht) (h2 s hs) h1
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := exists_inverse (hcont.comp hcont) (show -a ≤ 0 by linarith) hsqm
  have hψ4 : ∀ t ∈ Icc (-a) (g (g 0)), ψ t ∈ Icc (-a) 0 ∧ g (g (ψ t)) = t := fun t ht =>
    hψ3 t (by show t ∈ Icc (g (g (-a))) _; rw [hfix, hfix]; exact ht)
  refine ⟨ε, a, ψ, hε, hcont, heven, hmono, ha0, hfix, ?_, hbeta, ?_, ?_, ?_, ?_, hψ1, hψ2, fun ht => (hψ4 _ ht).1, fun ht => (hψ4 _ ht).2⟩
  · -- otherwise the period `2p`
    by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with e | hlt2
    · change g (g 0) = a at e
      refine hfallg 3 1 le_rfl ?_
      show g (g (g (g 0))) = g (g (g 0))
      rw [e, hga, hfix]
    -- the images of `[-a, a]`
    have hin : ∀ t ∈ Icc (-a) a, g 0 ≤ g t ∧ g t ≤ -a := fun t ht => by
      have h1 : g |t| = g t := by rcases abs_choice t with e | e <;> rw [e]; exact heven t
      have h2 : |t| ≤ a := abs_le.2 ht
      rw [← h1, ← hga]
      exact ⟨hmono.monotoneOn ⟨le_rfl, hb.le⟩ ⟨abs_nonneg _, h2.trans hab.le⟩ (abs_nonneg _),
        hmono.monotoneOn ⟨abs_nonneg _, h2.trans hab.le⟩ ⟨ha0.le, hab.le⟩ h2⟩
    have habs2 : ∀ t, |(rq x)^[p * 2] t| = |g (g t)| := fun t => by
      have h1 := hit 2 (ε * t)
      rw [← mul_assoc, hε2, one_mul] at h1
      rw [h1, hεa]
      show |g (g (ε * t))| = _
      have : g (ε * t) = g t := by rcases hε with e | e <;> rw [e] <;> [rw [one_mul]; rw [neg_one_mul, heven]]
      rw [this]
    refine hmax (p * 2) a (by omega) ⟨ha0, ?_, fun t ht => ?_, fun k l hkl hl => ?_⟩
    · rw [habs2, hga, hfix, abs_neg, abs_of_pos ha0]
    · refine abs_le.1 ?_
      rw [habs2]
      obtain ⟨h5, h6⟩ := hin t ht
      refine abs_le.2 ⟨?_, ?_⟩
      · rw [← hfix]
        exact hanti.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h6
      · exact (hanti.antitoneOn ⟨hbot, hg0.le⟩ ⟨by linarith, by linarith⟩ h5).trans hlt2.le
    · -- the images are disjoint
      have hsub : ∀ t ∈ Ioo (-a) a, t ∈ Ioo (-b) b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have himg : ∀ t ∈ Ioo (-a) a, |(rq x)^[p] t| = |g t| := fun t _ => by simp only [hg]; rw [hεa]
      -- the image of `(-a, a)` under `f^p` is outside
      have hout : ∀ t ∈ Ioo (-a) a, a ≤ |(rq x)^[p] t| ∧ (rq x)^[p] t ∈ Ioo (-b) b := fun t ht => by
        obtain ⟨h5, h6⟩ := hin t ⟨ht.1.le, ht.2.le⟩
        have h7 : |(rq x)^[p] t| = -g t := by rw [himg t ht, abs_of_neg (by linarith)]
        have h8 : -b < g 0 := by
          refine lt_of_le_of_ne hbot fun e => ?_
          rw [← e, heven, hgb] at hbeta
          exact hbeta.false
        exact ⟨by rw [h7]; linarith, abs_lt.1 (by rw [h7]; linarith)⟩
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
      have e : (rq x)^[l] v = (rq x)^[k] u := e
      rcases Nat.lt_or_ge l p with h1 | h1
      · exact Set.disjoint_left.1 (h.2.2.2 k l hkl h1) ⟨u, hsub u hu, rfl⟩ ⟨v, hsub v hv, e⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [Function.iterate_add_apply] at e
      obtain ⟨o1, o2⟩ := hout v hv
      have hu1 : |u| < a := abs_lt.2 hu
      rcases Nat.lt_or_ge k p with h2 | h2
      · rcases lt_trichotomy k j with h3 | rfl | h3
        · exact Set.disjoint_left.1 (h.2.2.2 k j h3 (by omega)) ⟨u, hsub u hu, rfl⟩ ⟨_, o2, e⟩
        · -- the same image: `f^k` is one-to-one on each half
          rcases Nat.eq_zero_or_pos k with rfl | h4
          · have e' : (rq x)^[p] v = u := e
            rw [e'] at o1
            linarith
          · have := h.abs_eq h2.le (abs_lt.2 o2).le (hu1.le.trans hab.le) h4 e
            linarith
        · exact Set.disjoint_left.1 (h.2.2.2 j k h3 h2) ⟨_, o2, e⟩ ⟨u, hsub u hu, rfl⟩
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h2
        rw [Function.iterate_add_apply] at e
        exact Set.disjoint_left.1 (h.2.2.2 i j (by omega) (by omega)) ⟨_, (hout u hu).2, rfl⟩ ⟨_, o2, e⟩
  · refine lt_of_le_of_ne hbot fun e => ?_
    change -b = g 0 at e
    rw [← e, heven, hgb] at hbeta
    exact hbeta.false
  · intro t h1 h2
    rcases le_or_gt 0 t with h3 | h3
    · exact hlt t h3 h2
    · have : g t < g (-a) := hanti ⟨by linarith, by linarith⟩ ⟨by linarith, h3.le⟩ h1
      linarith
  · intro t h1 h2
    exact gt_of_monotoneOn (hcont.comp hcont) h1 (hsqm.monotoneOn.mono (Icc_subset_Icc_right h2)) (by show g (g (-a)) = -a; rw [hfix, hfix])
      fun q _ e => hrepg 2 (by norm_num) q e
  · intro n
    refine ((finite_iterate_eq x (ε * -a) (p * n)).preimage (f := fun t => ε * t) fun s _ t _ e => ?_).subset fun t ht => ?_
    · have e' : ε * s = ε * t := e
      calc s = ε * (ε * s) := by rw [← mul_assoc, hε2, one_mul]
        _ = t := by rw [e', ← mul_assoc, hε2, one_mul]
    · have ht' : g^[n] t = -a := ht
      show (rq x)^[p * n] (ε * t) = ε * -a
      rw [hit, ht']

/-! ## The cuts at every depth -/

/-- **The cuts at every depth.** Let `P` be forward invariant, let `a` and `-a` fall on `P`, let the critical orbit miss `P` and not return to `0`, and let it be in `(-a, a)` only
at times `> p`. If there is no restrictive interval of a period `> p`, then for every `j ≥ 1` some point between `0` and `f^j(0)` falls on `P`. -/
theorem exists_cut (hren : ∀ i b, p < i → ¬ RestrictiveInterval x i b) {P : Set ℝ} (hP : ∀ t ∈ P, rq x t ∈ P) (ha0 : 0 < a) (haP : ∃ n, (rq x)^[n] a ∈ P)
    (haP' : ∃ n, (rq x)^[n] (-a) ∈ P) (hp : ∀ i, 1 ≤ i → (rq x)^[i] 0 ∈ Ioo (-a) a → p < i) (h0 : ∀ n, (rq x)^[n] 0 ∉ P)
    (hz : ∀ j, 1 ≤ j → (rq x)^[j] 0 ≠ 0) {j : ℕ} (hj : 1 ≤ j) : ∃ s n, Btw s 0 ((rq x)^[j] 0) ∧ (rq x)^[n] s ∈ P := by
  classical
  -- the points that are not cut from `0`
  set J : Set ℝ := {t | ∀ s ∈ uIcc 0 t, ∀ n, (rq x)^[n] s ∉ P} with hJ
  have hPn : ∀ n, ∀ t ∈ P, (rq x)^[n] t ∈ P := fun n t ht => by
    induction n with
    | zero => exact ht
    | succ n ih => rw [Function.iterate_succ_apply']; exact hP _ ih
  suffices hcl : ∀ j, 1 ≤ j → (rq x)^[j] 0 ∉ J by
    have h1 := hcl j hj
    simp only [hJ, mem_ofPred_eq] at h1
    push Not at h1
    obtain ⟨s, hs, n, hn⟩ := h1
    refine ⟨s, n, ?_, hn⟩
    have e0 : s ≠ 0 := fun e => h0 n (e ▸ hn)
    have e1 : s ≠ (rq x)^[j] 0 := fun e => h0 (n + j) (by rw [Function.iterate_add_apply, ← e]; exact hn)
    rcases mem_uIcc.1 hs with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl ⟨lt_of_le_of_ne h2 e0.symm, lt_of_le_of_ne h3 e1⟩
    · exact Or.inr ⟨lt_of_le_of_ne h2 e1.symm, lt_of_le_of_ne h3 e0⟩
  by_contra hcon
  push Not at hcon
  -- the first return to `J`
  set i := Nat.find hcon with hi
  obtain ⟨hi1, hiJ⟩ : 1 ≤ i ∧ (rq x)^[i] 0 ∈ J := Nat.find_spec hcon
  have hmin : ∀ k, 1 ≤ k → k < i → (rq x)^[k] 0 ∉ J := fun k hk hki h => Nat.find_min hcon hki ⟨hk, h⟩
  have hJsub : ∀ {t s}, t ∈ J → s ∈ uIcc 0 t → s ∈ J := fun {t s} ht hs r hr =>
    ht r (uIcc_subset_uIcc left_mem_uIcc hs hr)
  have hJneg : ∀ {t}, t ∈ J → -t ∈ J := fun {t} ht s hs n hn => by
    have hs' : -s ∈ uIcc 0 t := by
      rcases mem_uIcc.1 hs with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    refine ht _ hs' (n + 1) ?_
    rw [Function.iterate_succ_apply, rq_neg, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact hP _ hn
  have hJa : ∀ {t}, t ∈ J → t ∈ Ioo (-a) a := fun {t} ht => by
    constructor
    · by_contra h
      obtain ⟨n, hn⟩ := haP'
      exact ht (-a) (mem_uIcc.2 (Or.inr ⟨not_lt.1 h, by linarith⟩)) n hn
    · by_contra h
      obtain ⟨n, hn⟩ := haP
      exact ht a (mem_uIcc.2 (Or.inl ⟨ha0.le, not_lt.1 h⟩)) n hn
  have hi2 : p < i := hp i hi1 (hJa hiJ)
  have hiJ0 := hiJ
  -- `f^i` maps `J` into `J`
  have hstep : ∀ m, 1 ≤ m → ∀ t, t ∈ J → (rq x)^[m] t ∈ J → (rq x)^[m] 0 ∈ J := fun m hm t ht h s hs n hn => by
    rcases uIcc_subset_uIcc_union_uIcc (b := (rq x)^[m] t) hs with h1 | h1
    · exact h s h1 n hn
    · rw [uIcc_comm] at h1
      obtain ⟨r, hr, rfl⟩ := uIcc_subset_image ((continuous_rq x).iterate m) 0 t h1
      exact ht r hr (n + m) (by rw [Function.iterate_add_apply]; exact hn)
  have hmaps : ∀ t ∈ J, (rq x)^[i] t ∈ J := fun t ht s hs n hn => by
    rcases uIcc_subset_uIcc_union_uIcc (b := (rq x)^[i] 0) hs with h1 | h1
    · exact hiJ0 s h1 n hn
    · obtain ⟨r, hr, rfl⟩ := uIcc_subset_image ((continuous_rq x).iterate i) 0 t h1
      exact ht r hr (n + i) (by rw [Function.iterate_add_apply]; exact hn)
  -- the end of `J`
  have hbd : BddAbove J := ⟨a, fun t ht => (hJa ht).2.le⟩
  set b := sSup J with hb
  have habs : |(rq x)^[i] 0| ∈ J := by
    rcases abs_choice ((rq x)^[i] 0) with e | e <;> rw [e]
    · exact hiJ0
    · exact hJneg hiJ0
  have hb0 : 0 < b := (abs_pos.2 (hz i hi1)).trans_le (le_csSup hbd habs)
  have hle : ∀ t ∈ J, t ∈ Icc (-b) b := fun t ht => ⟨by linarith [le_csSup hbd (hJneg ht)], le_csSup hbd ht⟩
  have hIoo : Ioo (-b) b ⊆ J := by
    have hpos : ∀ t, 0 ≤ t → t < b → t ∈ J := fun t h1 h2 => by
      obtain ⟨u, hu, hu'⟩ := exists_lt_of_lt_csSup ⟨_, habs⟩ h2
      exact hJsub hu (mem_uIcc.2 (Or.inl ⟨h1, hu'.le⟩))
    rintro t ⟨h1, h2⟩
    rcases le_total 0 t with h3 | h3
    · exact hpos t h3 h2
    · have := hJneg (hpos (-t) (by linarith) (by linarith))
      rwa [neg_neg] at this
  have hIcc : MapsTo (rq x)^[i] (Icc (-b) b) (Icc (-b) b) := by
    have h1 : MapsTo (rq x)^[i] (Ioo (-b) b) (Icc (-b) b) := fun t ht => hle _ (hmaps t (hIoo ht))
    have h2 := h1.closure ((continuous_rq x).iterate i)
    rwa [closure_Ioo (by linarith), isClosed_Icc.closure_eq] at h2
  refine hren i b hi2 ⟨hb0, ?_, hIcc, fun k l hkl hli => ?_⟩
  · -- the end goes to an end
    refine le_antisymm (abs_le.2 (hIcc ⟨by linarith, le_rfl⟩)) ?_
    by_contra hlt
    have h1 : (rq x)^[i] b ∈ Ioo (-b) b := abs_lt.1 (not_le.1 hlt)
    obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds (((continuous_rq x).iterate i).continuousAt.preimage_mem_nhds (Ioo_mem_nhds h1.1 h1.2)) (exists_gt b)
    have h2 : (b + u) / 2 ∈ J := fun s hs n hn => by
      rw [uIcc_of_le (by linarith)] at hs
      rcases lt_or_ge s b with h3 | h3
      · exact hIoo ⟨by linarith [hs.1], h3⟩ s right_mem_uIcc n hn
      · refine hIoo (hsub ⟨h3, by linarith [hs.2]⟩) _ right_mem_uIcc n ?_
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
        exact hPn i _ hn
    linarith [le_csSup hbd h2]
  · -- the images are disjoint
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    refine hmin (i - l + k) (by omega) (by omega) (hstep _ (by omega) u (hIoo hu) ?_)
    rw [Function.iterate_add_apply, ← e, ← Function.iterate_add_apply, Nat.sub_add_cancel hli.le]
    exact hmaps v (hIoo hv)

/-! ## The cycles of `f` -/

/-- The union of the cycles of `f` through the points `ε s`, `s ∈ P`. -/
def spread (x ε : ℝ) (p : ℕ) (P : Set ℝ) : Set ℝ := ⋃ k ∈ Iio p, (fun s => (rq x)^[k] (ε * s)) '' P

lemma mem_spread {ε t : ℝ} {P : Set ℝ} : t ∈ spread x ε p P ↔ ∃ k < p, ∃ s ∈ P, (rq x)^[k] (ε * s) = t := by
  simp [spread]

/-- The cycles of `±f^p` in the restrictive interval give cycles of `f`. -/
lemma realCycles_spread (hp : 1 ≤ p) (h : RestrictiveInterval x p b) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {ψ : ℝ → ℝ} (hc : CoreMap (fun t => ε * (rq x)^[p] t) ψ a b)
    {P : Set ℝ} (hP : Cyc (fun t => ε * (rq x)^[p] t) b P) : RealCycles x (spread x ε p P) := by
  have hit := fun n t => iterate_sign (x := x) hε hp n t
  have hεm : ∀ s ∈ P, ε * s ∈ Ioo (-b) b := fun s hs => abs_lt.1 (by
    have : |ε * s| = |s| := by rcases hε with rfl | rfl <;> simp
    rw [this]; exact abs_lt.2 (hP.sub s hs))
  refine ⟨(finite_Iio p).biUnion fun k _ => hP.fin.image _, fun t ht => ?_, fun t ht => ?_, fun t ht e => ?_⟩
  · obtain ⟨k, hk, s, hs, rfl⟩ := mem_spread.1 ht
    rw [← Function.iterate_succ_apply' (rq x)]
    rcases Nat.lt_or_ge (k + 1) p with h1 | h1
    · exact mem_spread.2 ⟨k + 1, h1, s, hs, rfl⟩
    · refine mem_spread.2 ⟨0, hp, _, hP.maps s hs, ?_⟩
      have := hit 1 s
      rw [mul_one] at this
      rw [show k.succ = p by omega, this]; rfl
  · obtain ⟨k, hk, s, hs, rfl⟩ := mem_spread.1 ht
    obtain ⟨n, hn, e⟩ := hP.per s hs
    refine ⟨p * n, Nat.mul_pos hp hn, ?_⟩
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hit, e]
  · obtain ⟨k, hk, s, hs, rfl⟩ := mem_spread.1 ht
    rcases Nat.lt_or_ge (k + 1) p with h1 | h1
    · -- two images meet
      exact absurd (⟨_, hεm s hs, by rw [Function.iterate_succ_apply', e]⟩ : (rq x)^[k] (ε * s) ∈ (rq x)^[k + 1] '' Ioo (-b) b)
        (Set.disjoint_left.1 (h.2.2.2 k (k + 1) (by omega) h1) ⟨_, hεm s hs, rfl⟩)
    obtain rfl : p = k + 1 := by omega
    have h2 : (rq x)^[k + 1] (ε * s) = ε * (ε * (rq x)^[k + 1] s) := by simpa using hit 1 s
    rcases Nat.eq_zero_or_pos k with rfl | h3
    · -- the period `1`
      have hε1 : ε = 1 := by
        refine hε.resolve_right fun e1 => ?_
        have h4 := hc.mono ⟨le_rfl, h.1.le⟩ ⟨h.1.le, le_rfl⟩ h.1
        simp only [e1, zero_add, Function.iterate_one, rq] at h4
        nlinarith [h.1]
      subst hε1
      simp only [Function.iterate_zero_apply, one_mul] at e ⊢
      have h5 := hP.sub s hs
      have h6 : (fun t => 1 * (rq x)^[0 + 1] t) s = s := by simpa using e
      by_contra h7
      exact absurd h6 (hc.g_lt (by linarith [hc.apos]) h5.2).ne
    · rw [← Function.iterate_succ_apply' (rq x), h2] at e
      exact absurd (⟨_, hεm s hs, e.symm⟩ : ε * (ε * (rq x)^[k + 1] s) ∈ (rq x)^[k] '' Ioo (-b) b)
        (Set.disjoint_left.1 (h.2.2.2 0 k h3 (by omega)) ⟨_, hεm _ (hP.maps s hs), rfl⟩)

/-! ## Lemma T -/

/-- The largest period of a restrictive interval. -/
lemma RealFinitelyRenormalizable.exists_last (hx : x ∈ Icc (-2 : ℝ) (1 / 4)) (hfin : RealFinitelyRenormalizable x) :
    ∃ p b, 1 ≤ p ∧ RestrictiveInterval x p b ∧ ∀ i b', p < i → ¬ RestrictiveInterval x i b' := by
  classical
  obtain ⟨N, hN⟩ := hfin
  obtain ⟨b₁, hb₁⟩ := restrictiveInterval_one hx
  have h1 : ∃ b, RestrictiveInterval x 1 b := ⟨b₁, hb₁⟩
  obtain ⟨b, hb⟩ := Nat.findGreatest_spec (P := fun i => ∃ b, RestrictiveInterval x i b) (hN 1 b₁ hb₁) h1
  exact ⟨_, b, Nat.le_findGreatest (hN 1 b₁ hb₁) h1, hb, fun i b' hi h => Nat.findGreatest_is_greatest hi (hN i b' h) ⟨b', h⟩⟩

/-- **Lemma T at every finitely renormalizable real parameter with only repelling cycles.** Here "renormalizable" is meant on the intervals of the real line.
A critical orbit that falls on a cycle is allowed. -/
theorem nonempty_parameterRealization_of_real_finitely_renormalizable (hM : (x : ℂ) ∈ MandelbrotSet) (hrep : AllCyclesRepelling (x : ℂ))
    (hfin : RealFinitelyRenormalizable x) (bud : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud) := by
  by_cases hfall : ∃ n m, 1 ≤ m ∧ (rq x)^[m] ((rq x)^[n] 0) = (rq x)^[n] 0
  · -- the critical orbit falls on a repelling cycle
    obtain ⟨n, m, hm, e⟩ := hfall
    have hz : (fc (x : ℂ))^[m] (((rq x)^[n] 0 : ℝ) : ℂ) = ((rq x)^[n] 0 : ℝ) := by rw [iterate_fc_ofReal, e]
    refine nonempty_parameterRealization_of_falls_repelling hz (hrep m hm _ hz) (k := m + n - 1) ?_ bud
    have h1 : (x : ℂ) = fc (x : ℂ) ((0 : ℝ) : ℂ) := by rw [fc_ofReal]; simp [rq]
    have h2 : ∀ k, (fc (x : ℂ))^[k] (x : ℂ) = (fc (x : ℂ))^[k.succ] ((0 : ℝ) : ℂ) := fun k => by rw [Function.iterate_succ_apply, ← h1]
    rw [h2, show (m + n - 1).succ = m + n by omega, Function.iterate_add_apply, iterate_fc_ofReal, hz]
  push Not at hfall
  obtain ⟨p, b, hp, h, hmax⟩ := hfin.exists_last (by rw [← mandelbrot_real_slice]; exact hM)
  obtain ⟨ε, a, ψ, hε, hc⟩ := exists_coreMap hp h hmax hrep hfall
  have hit := fun n t => iterate_sign (x := x) hε hp n t
  have hεa : ∀ t, |ε * t| = |t| := fun t => by rcases hε with rfl | rfl <;> simp
  obtain ⟨P, u, v, y, hP, haP, hu, hv, hy, hyI, hgap⟩ := hc.good fun n e => by
    refine hfall (p * n) p hp ?_
    have h1 := hit n 0
    rw [mul_zero] at h1
    have h2 := hit 1 (-a)
    rw [mul_one] at h2
    rw [h1, e, h2]
    exact congrArg _ hc.fix
  have hS := realCycles_spread hp h hε hc hP
  have hmem : ∀ s ∈ P, ε * s ∈ spread x ε p P := fun s hs => mem_spread.2 ⟨0, hp, s, hs, rfl⟩
  have hper : ∀ n, (rq x)^[n] 0 ∉ spread x ε p P := fun n hn => by
    obtain ⟨m, hm, e⟩ := hS.per _ hn
    exact hfall n m hm e
  -- `±a` fall on the cycles
  have hfa : ∀ t, |t| = a → (rq x)^[p] t ∈ spread x ε p P := fun t ht => by
    have h1 : ε * (rq x)^[p] t = -a := by
      have h2 := hc.g_abs t
      rw [ht] at h2
      exact h2.symm.trans hc.g_a
    have h3 := hmem (-a) haP
    have h4 : (rq x)^[p] t = ε * -a := by
      rw [← h1, ← mul_assoc]
      rcases hε with e | e <;> rw [e] <;> norm_num
    rwa [h4]
  have ha := hc.apos
  -- the orbit is in `(-a, a)` only after the time `p`
  have htime : ∀ i, 1 ≤ i → (rq x)^[i] 0 ∈ Ioo (-a) a → p < i := fun i hi hI => by
    by_contra hcon
    have hab := hc.aB
    rcases (not_lt.1 hcon).lt_or_eq with h1 | rfl
    · exact h.ne_time hi h1 ⟨by linarith [hI.1], by linarith [hI.2]⟩
    · have h2 : |ε * (rq x)^[i] 0| < a := by rw [hεa]; exact abs_lt.2 hI
      have h3 : ε * (rq x)^[i] 0 < -a := hc.low
      linarith [(abs_lt.1 h2).1]
  have hcut := fun j (hj : 1 ≤ j) => exists_cut hmax hS.maps ha ⟨p, hfa a (abs_of_pos ha)⟩ ⟨p, hfa (-a) (by rw [abs_neg, abs_of_pos ha])⟩ htime hper
    (fun i hi => hfall 0 i hi) hj
  -- the points of the cycles in the interval
  have hback : ∀ t ∈ spread x ε p P, t ∈ Ioo (-b) b → ∃ s ∈ P, ε * s = t := fun t ht htb => by
    obtain ⟨k, hk, s, hs, rfl⟩ := mem_spread.1 ht
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact ⟨s, hs, rfl⟩
    · exact absurd (⟨_, htb, rfl⟩ : (rq x)^[k] (ε * s) ∈ (rq x)^[0] '' Ioo (-b) b) (Set.disjoint_right.1 (h.2.2.2 0 k hk0 hk)
        ⟨ε * s, abs_lt.1 (by rw [hεa]; exact abs_lt.2 (hP.sub s hs)), rfl⟩)
  have hub := hP.sub u hu
  have hvb := hP.sub v hv
  have hfr : ∃ᶠ n in atTop, (rq x)^[n] 0 ∈ {t | ε * t ∈ Ioo (-v) (-u)} := by
    rw [frequently_atTop]
    intro X
    obtain ⟨n, hn, h1⟩ := frequently_atTop.1 (hy _ (Ioo_mem_nhds hyI.1 hyI.2)) X
    refine ⟨p * n, hn.trans (Nat.le_mul_of_pos_left n hp), ?_⟩
    have h2 := hit n 0
    rw [mul_zero] at h2
    show ε * (rq x)^[p * n] 0 ∈ Ioo (-v) (-u)
    rw [h2, ← mul_assoc]
    rcases hε with rfl | rfl
    · simpa using h1
    · simpa using h1
  rcases hε with rfl | rfl
  · refine parameterRealization_of_real_cycles hS hM hrep hper hcut (u := u) (v := v) (by simpa using hmem u hu) (by simpa using hmem v hv) (fun t ht hI => ?_)
      (by simpa using hfr) bud
    obtain ⟨s, hs, e⟩ := hback t ht ⟨by linarith [hI.1, hvb.2], by linarith [hI.2, hub.1]⟩
    exact hgap s hs (by rw [← e, one_mul] at hI; exact hI)
  · refine parameterRealization_of_real_cycles hS hM hrep hper hcut (u := -v) (v := -u) (by simpa using hmem v hv) (by simpa using hmem u hu) (fun t ht hI => ?_)
      (hfr.mono fun n hn => ?_) bud
    · rw [neg_neg, neg_neg] at hI
      obtain ⟨s, hs, e⟩ := hback t ht ⟨by linarith [hI.1, hub.1], by linarith [hI.2, hvb.2]⟩
      exact hgap s hs ⟨by linarith [hI.2], by linarith [hI.1]⟩
    · have hn' : -1 * (rq x)^[n] 0 ∈ Ioo (-v) (-u) := hn
      exact ⟨by linarith [hn'.2], by linarith [hn'.1]⟩

/-- **A parameter with an attracting cycle is in the interior of `M`.** -/
lemma mem_interior_of_attracting {c z : ℂ} {n : ℕ} (hn : 1 ≤ n) (hz : (fc c)^[n] z = z) (h1 : ‖deriv ((fc c)^[n]) z‖ < 1) : c ∈ interior MandelbrotSet := by
  have hne : deriv ((fc c)^[n]) z ≠ 1 := fun e => by rw [e, norm_one] at h1; exact h1.false
  obtain ⟨ζ, h2, h3, h4⟩ := exists_cycle_continuation hz hne
  have hd : ContinuousAt (fun c' => deriv ((fc c')^[n]) (ζ c')) c := by
    have e : (fun c' => deriv ((fc c')^[n]) (ζ c')) = fun c' => iterDeriv n (c', ζ c') := funext fun c' => MLC.Foundations.Form.deriv_iterate_fc c' _ n
    rw [e]
    exact (continuous_iterDeriv n).continuousAt.comp (continuousAt_id.prodMk h3.continuousAt)
  have h5 : ∀ᶠ c' in 𝓝 c, ‖deriv ((fc c')^[n]) (ζ c')‖ < 1 := hd.norm.eventually (gt_mem_nhds (by show ‖deriv ((fc c)^[n]) (ζ c)‖ < 1; rw [h2]; exact h1))
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [h4, h5] with c' h6 h7 using mem_mandelbrot_of_attracting hn h6 h7

/-- **Lemma T at every finitely renormalizable real `x ∈ M`**, with no hypothesis on the cycles: with an attracting cycle `x` is in the interior of `M`, and an indifferent cycle
is `nonempty_parameterRealization_of_indifferent_cycle`. -/
theorem nonempty_parameterRealization_of_realFinitelyRenormalizable (hM : (x : ℂ) ∈ MandelbrotSet) (hfin : RealFinitelyRenormalizable x)
    (bud : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud) := by
  by_cases hrep : AllCyclesRepelling (x : ℂ)
  · exact nonempty_parameterRealization_of_real_finitely_renormalizable hM hrep hfin bud
  unfold AllCyclesRepelling at hrep
  push Not at hrep
  obtain ⟨n, hn, z, hz, h1⟩ := hrep
  rcases h1.lt_or_eq with h2 | h2
  · exact MLC.Research.nonempty_parameterRealization_of_interior (mem_interior_of_attracting hn hz h2) bud
  · exact nonempty_parameterRealization_of_indifferent_cycle hn hz h2 bud

end

end MLC.Quadratic
