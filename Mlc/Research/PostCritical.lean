import Mlc.Research.RepPairs
import Mlc.Foundations.FRiemLog

/-!
# The critical orbit and the periodic points that are not repelling

Let the critical orbit of `f_c`, `c ∈ M`, converge to a cycle (`InBasin c z N 0`). **Then every periodic point off this cycle is repelling**
(`repelling_of_inBasin`). This holds if the cycle is attracting (`inBasin_of_attracting`) or parabolic (`ParaPt.inBasin_zero`).

Proof. The closure `P` of the critical orbit is countable and compact, and `p ∉ P`. So some segment from `p` to a point `w ∉ K` does not meet `P`, and a convex
neighbourhood `D` of it does not meet the critical orbit. The branches `g_k` of `f^{-Qk}` on `D` with `g_k(p) = p` are bounded. If `p` is not repelling,
`|g_k'(p)| ≥ 1`, so a limit `g` is an open map; its values are in `K`, as the potential is divided by `2^{Qk}`. So `g(w)` is inside `K`, but
`g_k(w) → g(w)` and `g_k(w) ∉ K`.

By hand: the statement is a case of a theorem of Fatou; this proof was not taken from a source. No improvement on the literature.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c z p : ℂ} {N Q : ℕ}

/-- **The branch of `f_c^k` on a set with square roots** off the first `k` points of the critical orbit. -/
theorem exists_branch_of_hasSqrtProperty {D : Set ℂ} (hD : MLC.Foundations.Riem.HasSqrtProperty D) {x₀ : ℂ} (hx₀ : x₀ ∈ D) (k : ℕ)
    (hE : ∀ j < k, (fc c)^[j] c ∉ D) : ∀ y₀, (fc c)^[k] y₀ = x₀ →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ (∀ x ∈ D, (fc c)^[k] (g x) = x) ∧ g x₀ = y₀ := by
  induction k with
  | zero => exact fun y₀ hy => ⟨id, differentiableOn_id, fun z _ => rfl, hy.symm⟩
  | succ k ih =>
    intro y₀ hy
    rw [Function.iterate_succ_apply] at hy
    obtain ⟨h, hd, hfh, hh₀⟩ := ih (fun j hj => hE j (by omega)) _ hy
    have hne : ∀ x ∈ D, h x - c ≠ 0 := fun x hx e => hE k (by omega) (by
      have := hfh x hx
      rw [sub_eq_zero.1 e] at this
      rwa [this])
    obtain ⟨q, hqd, hq2⟩ := hD (fun x => h x - c) (hd.sub_const c) hne
    have hq' : ∀ ε : ℂ, ε ^ 2 = 1 → ∀ x ∈ D, (fc c)^[k + 1] (ε * q x) = x := fun ε hε x hx => by
      rw [Function.iterate_succ_apply, fc_eq, mul_pow, hε, one_mul, hq2 x hx, sub_add_cancel, hfh x hx]
    have h0 : y₀ ^ 2 = q x₀ ^ 2 := by rw [hq2 _ hx₀, hh₀, fc_eq]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h0 with e | e
    · exact ⟨fun x => 1 * q x, hqd.const_mul 1, hq' 1 (by norm_num), by simp [e]⟩
    · exact ⟨fun x => -1 * q x, hqd.const_mul (-1), hq' (-1) (by norm_num), by simp [e]⟩

/-- **The branch of `f_c^k` on a convex set** off the first `k` points of the critical orbit. -/
theorem exists_branch_of_convex {D : Set ℂ} (hD : Convex ℝ D) (hDo : IsOpen D) {x₀ : ℂ} (hx₀ : x₀ ∈ D) (k : ℕ)
    (hE : ∀ j < k, (fc c)^[j] c ∉ D) : ∀ y₀, (fc c)^[k] y₀ = x₀ →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D ∧ (∀ x ∈ D, (fc c)^[k] (g x) = x) ∧ g x₀ = y₀ :=
  exists_branch_of_hasSqrtProperty (MLC.Foundations.Riem.hasSqrtProperty_of_convex hD hDo) hx₀ k hE

/-- The branches of `f_c^{Qk}` that fix the point `p`, with a common bound and their derivatives at `p`. -/
lemma exists_fixed_branches {D : Set ℂ} (hD : Convex ℝ D) (hDo : IsOpen D) (hDb : Bornology.IsBounded D) (hp : p ∈ D)
    (hE : ∀ j, (fc c)^[j] c ∉ D) (hz : (fc c)^[Q] p = p) : ∃ (g : ℕ → ℂ → ℂ) (B : ℝ), (∀ k, DifferentiableOn ℂ (g k) D) ∧
      (∀ k, ∀ x ∈ D, (fc c)^[Q * k] (g k x) = x) ∧ (∀ k, ∀ x ∈ D, ‖g k x‖ ≤ B) ∧
      ∀ k, deriv ((fc c)^[Q]) p ^ k * deriv (g k) p = 1 := by
  have hfix : ∀ k, (fc c)^[Q * k] p = p := fun k => by rw [Function.iterate_mul]; exact Function.iterate_fixed hz k
  choose g hd hf hgp using fun k => exists_branch_of_convex hD hDo hp (Q * k) (fun j _ => hE j) p (hfix k)
  obtain ⟨B, hB⟩ := (hDb.isCompact_closure.image (continuous_green_function c)).isBounded.bddAbove
  refine ⟨g, _, hd, hf, fun k x hx => norm_le_of_green_le c (B := B) ?_, fun k => ?_⟩
  · have h1 := green_iterate c (Q * k) (g k x)
    rw [hf k x hx] at h1
    have h2 : green_function c x ≤ B := hB ⟨x, subset_closure hx, rfl⟩
    have h3 := green_function_nonneg c (g k x)
    have h4 : (1 : ℝ) ≤ 2 ^ (Q * k) := one_le_pow₀ (by norm_num)
    nlinarith
  · have h1 : HasDerivAt (g k) (deriv (g k) p) p := ((hd k).differentiableAt (hDo.mem_nhds hp)).hasDerivAt
    have h2 : HasDerivAt ((fc c)^[Q * k]) (deriv ((fc c)^[Q * k]) p) (g k p) := by
      rw [hgp k]; exact (differentiable_iterate_fc c _ p).hasDerivAt
    rw [← norm_deriv_iterate_mul hz]
    refine (h2.comp p h1).unique ((hasDerivAt_id p).congr_of_eventuallyEq ?_)
    filter_upwards [hDo.mem_nhds hp] with x hx using hf k x hx

/-- **An attracting cycle attracts the critical orbit.** -/
theorem inBasin_of_attracting (hz : (fc c)^[Q] p = p) (h : ‖deriv ((fc c)^[Q]) p‖ < 1) : InBasin c p Q 0 := by
  obtain ⟨μ, hμ1, hμ2⟩ := exists_between h
  have hμ0 : 0 ≤ μ := (norm_nonneg _).trans hμ1.le
  have hda : HasDerivAt ((fc c)^[Q]) (deriv ((fc c)^[Q]) p) p := (differentiable_iterate_fc c _ p).hasDerivAt
  have hev : ∀ᶠ x in 𝓝 p, ‖(fc c)^[Q] x - p‖ ≤ μ * ‖x - p‖ := by
    filter_upwards [(hasDerivAt_iff_isLittleO.1 hda).def (sub_pos.2 hμ1)] with x hx
    rw [hz, smul_eq_mul] at hx
    have h1 := norm_le_norm_add_norm_sub' ((fc c)^[Q] x - p) ((x - p) * deriv ((fc c)^[Q]) p)
    rw [norm_mul] at h1
    nlinarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hit : ∀ x ∈ ball p r, ∀ t : ℕ, ‖(fc c)^[Q * t] x - p‖ ≤ μ ^ t * ‖x - p‖ := by
    intro x hx t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : (fc c)^[Q * t] x ∈ ball p r := by
        rw [mem_ball, dist_eq_norm] at hx ⊢
        exact ih.trans_lt ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hμ0 hμ2.le)).trans_lt hx)
      rw [show Q * (t + 1) = Q + Q * t by ring, Function.iterate_add_apply, pow_succ']
      exact (hball _ h1).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih hμ0)
  have hbas : ∀ x ∈ ball p r, Tendsto (fun t : ℕ => (fc c)^[Q * t] x) atTop (𝓝 p) := fun x hx => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (hit x hx) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ2).mul_const ‖x - p‖
  by_cases hE : ∃ j, (fc c)^[j] c ∈ ball p r
  · obtain ⟨j, hj⟩ := hE
    refine InBasin.of_iterate (i := j + 1) ⟨0, 0, ?_⟩
    rw [Function.iterate_succ_apply, fc_zero_eq]
    simpa using hbas _ hj
  push Not at hE
  exfalso
  obtain ⟨g, B, hd, -, hB, hder⟩ := exists_fixed_branches (convex_ball p r) isOpen_ball isBounded_ball (mem_ball_self hr) hE hz
  set l := deriv ((fc c)^[Q]) p with hl
  have hr2 : 0 < r / 2 := by linarith
  have hbd : ∀ k, ‖deriv (g k) p‖ ≤ B / (r / 2) := fun k => by
    have hs : closedBall p (r / 2) ⊆ ball p r := closedBall_subset_ball (by linarith)
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2 (((hd k).mono (by
      rw [closure_ball _ hr2.ne']; exact hs)).diffContOnCl) fun x hx => hB k x (hs (sphere_subset_closedBall hx))
  have h1 : Tendsto (fun k : ℕ => ‖l‖ ^ k * (B / (r / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg l) h).mul_const (B / (r / 2))
  obtain ⟨k, hk⟩ := (h1.eventually_lt_const one_pos).exists
  have h2 := congrArg norm (hder k)
  rw [norm_mul, norm_pow, norm_one] at h2
  have h3 := mul_le_mul_of_nonneg_left (hbd k) (pow_nonneg (norm_nonneg l) k)
  linarith

/-- A periodic point in the basin of a cycle is on this cycle. -/
lemma mem_cycle_of_inBasin (hQ : 1 ≤ Q) (hp : (fc c)^[Q] p = p) (h : InBasin c z N p) : ∃ i, (fc c)^[i] z = p := by
  obtain ⟨j, e, h⟩ := h
  have hsub : Tendsto (fun s : ℕ => Q * s) atTop atTop := tendsto_id.const_mul_atTop' (by omega)
  have h1 := (h.comp hsub).congr (f₂ := fun _ => (fc c)^[j] p) fun s => by
    simp only [Function.comp_apply]
    rw [Function.iterate_add_apply, show N * (Q * s) = Q * (N * s) by ring, Function.iterate_mul, Function.iterate_fixed hp]
  have h2 : (fc c)^[j] p = (fc c)^[e] z := tendsto_nhds_unique tendsto_const_nhds h1
  refine ⟨(Q * j - j) + e, ?_⟩
  have : j ≤ Q * j := Nat.le_mul_of_pos_left _ (by omega)
  rw [Function.iterate_add_apply, ← h2, ← Function.iterate_add_apply, Nat.sub_add_cancel this, Function.iterate_mul]
  exact Function.iterate_fixed hp j

/-- The closure of the critical orbit is contained in a countable compact set. -/
lemma exists_countable_compact (hN : 1 ≤ N) (h : InBasin c z N c) : ∃ P : Set ℂ, IsCompact P ∧ P.Countable ∧ (∀ j, (fc c)^[j] c ∈ P) ∧
    ∀ x ∈ P, (∃ j, (fc c)^[j] c = x) ∨ ∃ i, (fc c)^[i] z = x := by
  obtain ⟨j, e, h⟩ := h
  have ht : ∀ r, Tendsto (fun t : ℕ => (fc c)^[r] ((fc c)^[j + N * t] c)) atTop (𝓝 ((fc c)^[r] ((fc c)^[e] z))) := fun r =>
    ((continuous_iterate_fc c r).tendsto _).comp h
  refine ⟨(⋃ r ∈ Finset.range N, insert ((fc c)^[r] ((fc c)^[e] z)) (range fun t : ℕ => (fc c)^[r] ((fc c)^[j + N * t] c))) ∪
    ⋃ i ∈ Finset.range j, {(fc c)^[i] c}, ?_, ?_, fun i => ?_, ?_⟩
  · exact ((Finset.range N).isCompact_biUnion fun r _ => (ht r).isCompact_insert_range).union
      ((Finset.range j).isCompact_biUnion fun i _ => isCompact_singleton)
  · exact ((Finset.range N).countable_toSet.biUnion fun r _ => (countable_range _).insert _).union
      ((Finset.range j).countable_toSet.biUnion fun i _ => countable_singleton _)
  · rcases lt_or_ge i j with hi | hi
    · exact Or.inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) rfl)
    · refine Or.inl (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt (i - j) hN))) (Or.inr ⟨(i - j) / N, ?_⟩))
      simp only
      rw [← Function.iterate_add_apply]; congr 1
      have := Nat.mod_add_div (i - j) N; omega
  · rintro x (hx | hx)
    · simp only [mem_iUnion] at hx
      obtain ⟨r, -, rfl | ⟨t, rfl⟩⟩ := hx
      · exact Or.inr ⟨r + e, Function.iterate_add_apply _ _ _ _⟩
      · exact Or.inl ⟨r + (j + N * t), Function.iterate_add_apply _ _ _ _⟩
    · simp only [mem_iUnion] at hx
      obtain ⟨i, -, rfl⟩ := hx
      exact Or.inl ⟨i, rfl⟩

/-- A segment from `p` to a point off `K` that does not meet a countable set. -/
lemma exists_segment {P : Set ℂ} (hP : P.Countable) (hp : p ∉ P) : ∃ w, w ∉ K c ∧ Disjoint (segment ℝ p w) P := by
  set T : ℝ := max (48 * (1 + ‖c‖)) (Real.exp 0 + 1) + ‖p‖ + 1 with hT
  have hT0 : 0 < T := by
    have : 0 ≤ 48 * (1 + ‖c‖) := by positivity
    have := this.trans (le_max_left _ (Real.exp 0 + 1))
    have := norm_nonneg p
    linarith
  have hK : ∀ t : ℝ, p + (T + t * I) ∉ K c := by
    intro t ht
    have h1 := norm_le_of_green_le c (((green_function_eq_zero_iff_mem_K c _).2 ht).le)
    have h2 : T ≤ ‖(T + t * I : ℂ)‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      simp [abs_of_pos hT0]
    have h3 : ‖(T + t * I : ℂ)‖ ≤ ‖p + (T + t * I)‖ + ‖p‖ := by
      have := norm_sub_le (p + (T + t * I : ℂ)) p
      rwa [add_sub_cancel_left] at this
    linarith
  by_contra hno
  push Not at hno
  have hbad : ∀ t : ℝ, ∃ x ∈ P, ∃ s : ℝ, 0 < s ∧ x = p + s * (T + t * I) := by
    intro t
    obtain ⟨x, hx1, hx2⟩ := Set.not_disjoint_iff.1 (hno _ (hK t))
    rw [segment_eq_image'] at hx1
    obtain ⟨s, ⟨hs, -⟩, rfl⟩ := hx1
    refine ⟨_, hx2, s, lt_of_le_of_ne hs fun e => hp ?_, by simp; ring⟩
    rw [← e] at hx2; simpa using hx2
  choose x hx s hs hxs using hbad
  have hinj : Function.Injective fun t => (⟨x t, hx t⟩ : P) := by
    intro t t' e
    have e : x t = x t' := congrArg Subtype.val e
    rw [hxs, hxs, add_right_inj] at e
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp at e1 e2
    have e3 : s t = s t' := e1.resolve_right hT0.ne'
    rw [e3] at e2
    exact mul_left_cancel₀ (hs t').ne' e2
  have : Countable P := hP.to_subtype
  have : Countable ℝ := hinj.countable
  exact not_countable (α := ℝ) this

/-- **Off the cycle that attracts the critical orbit all periodic points are repelling.** -/
theorem repelling_of_inBasin (hN : 1 ≤ N) (hb : InBasin c z N 0) (hQ : 1 ≤ Q) (hp : (fc c)^[Q] p = p)
    (hne : ∀ i, (fc c)^[i] z ≠ p) : 1 < ‖deriv ((fc c)^[Q]) p‖ := by
  have hbc : InBasin c z N c := by simpa [fc_zero_eq] using hb.iterate 1
  obtain ⟨P, hPc, hPn, hPo, hPm⟩ := exists_countable_compact hN hbc
  have hpP : p ∉ P := fun h => by
    rcases hPm p h with ⟨j, hj⟩ | ⟨i, hi⟩
    · obtain ⟨i, hi⟩ := mem_cycle_of_inBasin hQ hp (hj ▸ hbc.iterate j); exact hne i hi
    · exact hne i hi
  obtain ⟨w, hw, hdis⟩ := exists_segment (c := c) hPn hpP
  have hseg : IsCompact (segment ℝ p w) := by
    rw [segment_eq_image_lineMap]; exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨η, hη, hsub⟩ := hseg.exists_thickening_subset_open hPc.isClosed.isOpen_compl fun x hx => disjoint_left.1 hdis hx
  set D := thickening η (segment ℝ p w) with hD
  have hDo : IsOpen D := isOpen_thickening
  have hDc : Convex ℝ D := (convex_segment p w).thickening η
  have hpD : p ∈ D := self_subset_thickening hη _ (left_mem_segment ℝ p w)
  have hwD : w ∈ D := self_subset_thickening hη _ (right_mem_segment ℝ p w)
  obtain ⟨g, B, hd, hf, hB, hder⟩ := exists_fixed_branches hDc hDo hseg.isBounded.thickening hpD (fun j h => hsub h (hPo j)) hp
  by_contra hrep
  have hrep := not_lt.1 hrep
  have hge : ∀ k, 1 ≤ ‖deriv (g k) p‖ := fun k => by
    have h1 := congrArg norm (hder k)
    rw [norm_mul, norm_pow, norm_one] at h1
    have h2 := pow_le_one₀ (norm_nonneg _) hrep (n := k)
    nlinarith [norm_nonneg (deriv (g k) p)]
  obtain ⟨h, φ, hφ, hlim, hhd⟩ := MLC.Foundations.Riem.montel_of_bounded hDo hd hB
  have hder' : Tendsto (fun k => deriv (g (φ k)) p) atTop (𝓝 (deriv h p)) :=
    (hlim.deriv (Eventually.of_forall fun k => hd (φ k)) hDo).tendsto_at hpD
  have hdh : 1 ≤ ‖deriv h p‖ := ge_of_tendsto' hder'.norm fun k => hge _
  have hgr : ∀ x ∈ D, Tendsto (fun k => green_function c (g (φ k) x)) atTop (𝓝 0) := fun x hx => by
    have h1 : Tendsto (fun k => green_function c x / 2 ^ (Q * φ k)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        ((tendsto_id.const_mul_atTop' (by omega : 0 < Q)).comp hφ.tendsto_atTop))
    refine h1.congr fun k => ?_
    have h2 := green_iterate c (Q * φ k) (g (φ k) x)
    rw [hf _ x hx] at h2
    rw [h2]; field_simp
  have hhK : ∀ x ∈ D, h x ∈ K c := fun x hx => (green_function_eq_zero_iff_mem_K c _).1
    (tendsto_nhds_unique (((continuous_green_function c).tendsto _).comp (hlim.tendsto_at hx)) (hgr x hx))
  rcases (hhd.analyticOnNhd hDo).is_constant_or_isOpen hDc.isPreconnected with ⟨a, ha⟩ | hopen
  · have : deriv h p = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ => a) (by filter_upwards [hDo.mem_nhds hpD] with x hx using ha x hx)]
      exact deriv_const _ _
    rw [this, norm_zero] at hdh; linarith
  · have h1 : h '' D ∈ 𝓝 (h w) := (hopen D subset_rfl hDo).mem_nhds ⟨w, hwD, rfl⟩
    obtain ⟨k, x, hx, hk⟩ := ((hlim.tendsto_at hwD).eventually h1).exists
    have h2 := (green_function_eq_zero_iff_mem_K c _).2 (hhK x hx)
    rw [hk] at h2
    have h3 := green_iterate c (Q * φ k) (g (φ k) w)
    rw [hf _ w hwD, h2, mul_zero] at h3
    exact hw ((green_function_eq_zero_iff_mem_K c _).1 h3)

/-- **One cycle that is not repelling**, for a parabolic `f_c`. -/
theorem ParaPt.repelling (P : ParaPt c z N) (hQ : 1 ≤ Q) (hp : (fc c)^[Q] p = p) (hne : ∀ i, (fc c)^[i] z ≠ p) :
    1 < ‖deriv ((fc c)^[Q]) p‖ := repelling_of_inBasin P.pos P.inBasin_zero hQ hp hne

end

end MLC.Quadratic
