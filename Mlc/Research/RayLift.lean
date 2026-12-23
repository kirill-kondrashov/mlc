import Mlc.Research.RegionPull

/-!
# Lifting rays along a branch of the inverse of `f_c^M`

* `eqOn_of_lift`: two continuous maps on a connected set with the same image under `f_c^M`, equal at one point, are equal if `f_c^M` has no
  critical point on the first one.
* `exists_level`: if `K_c` without the sides of finitely many pairs is inside an open set `O`, the points of low level off these sides are
  in `O` too; so are the rays whose angles are outside the pairs (`dynRay_mem_of_level`).
* **`lands_of_lift`**: let `G` be a branch on `O`, let the ray `φ₀` land at `ζ ∈ O` and the ray `φ₀'`, `2^M φ₀' ≡ φ₀`, at `G(ζ)`. If the rays
  with angles between `φ₀` and `φ₁` are in `O` at low levels, and `φ₁` lands at `v ∈ O`, the ray `φ₀' + (φ₁ - φ₀)/2^M` lands at `G(v)`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

theorem eqOn_of_lift {X : Type*} [TopologicalSpace X] {M : ℕ} {T : Set X} (hT : IsPreconnected T) {P Q : X → ℂ} (hP : ContinuousOn P T)
    (hQ : ContinuousOn Q T) (hPQ : ∀ t ∈ T, (fc c)^[M] (P t) = (fc c)^[M] (Q t)) (hd : ∀ t ∈ T, deriv ((fc c)^[M]) (P t) ≠ 0) {t₀ : X}
    (ht₀ : t₀ ∈ T) (h0 : P t₀ = Q t₀) : ∀ t ∈ T, P t = Q t := by
  have hopen : ∀ t ∈ T, P t = Q t → ∀ᶠ x in 𝓝[T] t, P x = Q x := by
    intro t ht e
    obtain ⟨μ, hμ, ρ, hρ, δ, hδ, hinj⟩ := iterate_injective_near (hd t ht)
    have h1 := (hP t ht).eventually (ball_mem_nhds (P t) hρ)
    have h2 := (hQ t ht).eventually (show ball (P t) ρ ∈ 𝓝 (Q t) by rw [← e]; exact ball_mem_nhds _ hρ)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with x g1 g2 hx
    exact iterate_local_inverse_unique hμ (hinj c (by simpa using hδ)) (mem_ball_iff_norm.1 g1).le (mem_ball_iff_norm.1 g2).le (hPQ x hx)
  have hopen' : ∀ t ∈ T, P t ≠ Q t → ∀ᶠ x in 𝓝[T] t, P x ≠ Q x := fun t ht e => by
    have := (hP t ht).sub (hQ t ht)
    filter_upwards [this.eventually (isOpen_ne.mem_nhds (sub_ne_zero.2 e))] with x hx using sub_ne_zero.1 hx
  intro t ht
  by_contra hne
  set W₁ := interior {x | x ∈ T → P x = Q x}
  set W₂ := interior {x | x ∈ T → P x ≠ Q x}
  obtain ⟨z, hz, h1, h2⟩ := hT W₁ W₂ isOpen_interior isOpen_interior (fun z hz => by
      by_cases h : P z = Q z
      · exact Or.inl (mem_interior_iff_mem_nhds.2 (mem_nhdsWithin_iff_eventually.1 (hopen z hz h)))
      · exact Or.inr (mem_interior_iff_mem_nhds.2 (mem_nhdsWithin_iff_eventually.1 (hopen' z hz h))))
    ⟨t₀, ht₀, mem_interior_iff_mem_nhds.2 (mem_nhdsWithin_iff_eventually.1 (hopen t₀ ht₀ h0))⟩
    ⟨t, ht, mem_interior_iff_mem_nhds.2 (mem_nhdsWithin_iff_eventually.1 (hopen' t ht hne))⟩
  exact interior_subset h2 hz (interior_subset h1 hz)

lemma continuousOn_dynRay_of_mem (hc : c ∈ MandelbrotSet) : ContinuousOn (fun q : ℝ × ℝ => dynRay c q.1 q.2) (univ ×ˢ Ioi 1) := by
  have := continuousOn_dynRay_snd c
  rwa [show eG c = 1 from exp_green_zero_of_mem hc] at this

/-- **Points of low level off the sides.** -/
theorem exists_level {ι : Type*} (hc : c ∈ MandelbrotSet) (S : Finset ι) {A B : ι → ℝ} {v : ι → ℂ}
    (hAB : ∀ d ∈ S, A d < B d ∧ B d < A d + 1) (hv : ∀ d ∈ S, Lands c (A d) (v d) ∧ Lands c (B d) (v d)) {O : Set ℂ} (hO : IsOpen O)
    (hXO : regionK c S A B v ⊆ O) :
    ∃ s₀ > (1 : ℝ), ∀ x, green_function c x ≤ Real.log s₀ → (∀ d ∈ S, ¬ PtSide (psiU c) (A d) (B d) (v d) x) → x ∈ O := by
  set C : ℕ → Set ℂ := fun n => {x | green_function c x ≤ 1 / ((n : ℝ) + 1)} \ ⋃ d ∈ S, sideSet c (A d) (B d) (v d) with hC
  have hopen : IsOpen (⋃ d ∈ S, sideSet c (A d) (B d) (v d)) :=
    isOpen_biUnion fun d hd => isOpen_sideSet hc (hAB d hd).1 (hAB d hd).2 (hv d hd).1 (hv d hd).2
  have hcomp : ∀ n, IsCompact (C n) := fun n => by
    refine IsCompact.diff (Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_green_function c) continuous_const) ?_) hopen
    refine (Metric.isBounded_closedBall (x := (0 : ℂ))
      (r := max (48 * (1 + ‖c‖)) (Real.exp (1 / ((n : ℝ) + 1)) + 1))).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff]; exact norm_le_of_green_le c hx
  have hanti : Antitone C := fun m n hmn => by
    refine sdiff_subset_sdiff_left fun x hx => le_trans (show green_function c x ≤ _ from hx) ?_
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
  have hsub : ⋂ n, C n ⊆ O := fun x hx => by
    rw [mem_iInter] at hx
    refine hXO ⟨?_, (hx 0).2⟩
    refine (green_function_eq_zero_iff_mem_K c x).1 (le_antisymm ?_ (green_function_nonneg c x))
    exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => (hx n).1
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact (directed_of_isDirected_le fun _ _ h => hanti h) hcomp
    (hO.mem_nhdsSet.2 hsub)
  refine ⟨Real.exp (1 / ((n : ℝ) + 1)), Real.one_lt_exp_iff.2 (by positivity), fun x hx hS => hn ⟨?_, ?_⟩⟩
  · rwa [Real.log_exp] at hx
  · simp only [mem_iUnion, not_exists]; exact hS

/-- The angle of a point of a ray on a side is in the sector. -/
lemma angle_of_side (hc : c ∈ MandelbrotSet) {a b φ s : ℝ} {w : ℂ} (hab : a < b) (hba : b < a + 1) (ha : Lands c a w) (hb : Lands c b w)
    (hs : 1 < s) (hx : PtSide (psiU c) a b w (dynRay c φ s)) : ∃ m : ℤ, a < φ + m ∧ φ + m < b := by
  have hψ := isInvBottcher_psiU hc
  have hl : 0 < Real.log s := Real.log_pos hs
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, a < φ + m ∧ φ + m ≤ a + 1 := by
    refine ⟨⌊a - φ⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (a - φ), Int.floor_le (a - φ)]
  refine ⟨m, hm1, ?_⟩
  have e : dynRay c φ s = extRay (psiU c) (φ + m) (Real.log s) := by
    rw [extRay_add_int, extRay_eq_dynRay, Real.exp_log (by linarith)]
  rw [e] at hx
  by_contra hcon
  push Not at hcon
  rcases hcon.eq_or_lt with h | h
  · exact PtSide.not_mem hx (Or.inr ⟨_, hl, Or.inr (by rw [h])⟩)
  rcases hm2.eq_or_lt with h' | h'
  · exact PtSide.not_mem hx (Or.inr ⟨_, hl, Or.inl (by rw [h', extRay_add_one])⟩)
  · exact not_side_opposite hc hab hba ha hb hx
      (hψ.opposite_extRay hab (tendsto_extRay_of_dynRay hb) 0 (by push_cast; linarith) (by push_cast; linarith) hl)

/-- The rays with angles outside the pairs are in `O` at low levels. -/
lemma dynRay_mem_of_level {ι : Type*} (hc : c ∈ MandelbrotSet) {S : Finset ι} {A B : ι → ℝ} {v : ι → ℂ}
    (hAB : ∀ d ∈ S, A d < B d ∧ B d < A d + 1) (hv : ∀ d ∈ S, Lands c (A d) (v d) ∧ Lands c (B d) (v d)) {O : Set ℂ} {s₀ : ℝ}
    (hs₀ : ∀ x, green_function c x ≤ Real.log s₀ → (∀ d ∈ S, ¬ PtSide (psiU c) (A d) (B d) (v d) x) → x ∈ O) {φ s : ℝ} (hs : 1 < s)
    (hs' : s ≤ s₀) (hφ : ∀ d ∈ S, ∀ m : ℤ, ¬ (A d < φ + m ∧ φ + m < B d)) : dynRay c φ s ∈ O := by
  refine hs₀ _ ?_ fun d hd hx => ?_
  · rw [green_dynRay (by rw [exp_green_zero_of_mem hc]; exact hs)]
    exact Real.log_le_log (by linarith) hs'
  · obtain ⟨m, hm⟩ := angle_of_side hc (hAB d hd).1 (hAB d hd).2 (hv d hd).1 (hv d hd).2 hs hx
    exact hφ d hd m hm

/-- **Lifting a landing ray along a branch.** -/
theorem lands_of_lift (hc : c ∈ MandelbrotSet) {M : ℕ} {G : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hGc : ContinuousOn G O)
    (hG : ∀ u ∈ O, (fc c)^[M] (G u) = u) (hGd : ∀ u ∈ O, deriv ((fc c)^[M]) (G u) ≠ 0) {φ₀ φ₁ φ₀' : ℝ} {v ζ : ℂ}
    (e : ∃ i : ℤ, (2 : ℝ) ^ M * φ₀' = φ₀ + i) (l₀ : Lands c φ₀ ζ) (hζ : ζ ∈ O) (l₁ : Lands c φ₁ v) (hv : v ∈ O)
    (l₀' : Lands c φ₀' (G ζ)) {s₀ : ℝ} (hs₀ : 1 < s₀) (harc : ∀ φ ∈ uIcc φ₀ φ₁, ∀ s, 1 < s → s ≤ s₀ → dynRay c φ s ∈ O) :
    Lands c (φ₀' + (φ₁ - φ₀) / 2 ^ M) (G v) := by
  obtain ⟨i, hi⟩ := e
  have hG1 := exp_green_zero_of_mem hc
  have hpow : ∀ {τ : ℝ}, 1 < τ → 1 < τ ^ (2 ^ M) := fun h => one_lt_pow₀ h (by positivity)
  obtain ⟨τ₀, hτ₀, hτs⟩ : ∃ τ₀ > (1 : ℝ), τ₀ ^ (2 ^ M) ≤ s₀ := by
    have h1 : ∀ᶠ τ in 𝓝[>] (1 : ℝ), τ ^ (2 ^ M) < s₀ := by
      have : ContinuousAt (fun τ : ℝ => τ ^ (2 ^ M)) 1 := by fun_prop
      exact nhdsWithin_le_nhds (this.eventually (Iio_mem_nhds (by simpa using hs₀)))
    obtain ⟨τ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨τ, h3, h2.le⟩
  have hle : ∀ {τ : ℝ}, 1 < τ → τ ≤ τ₀ → τ ^ (2 ^ M) ≤ s₀ := fun h h' => (pow_le_pow_left₀ (by linarith) h' _).trans hτs
  set T : Set (ℝ × ℝ) := uIcc φ₀ φ₁ ×ˢ Ioc 1 τ₀ with hT
  have hTc : IsPreconnected T := (isPreconnected_uIcc).prod isPreconnected_Ioc
  set P : ℝ × ℝ → ℂ := fun q => G (dynRay c q.1 (q.2 ^ (2 ^ M))) with hP
  set Q : ℝ × ℝ → ℂ := fun q => dynRay c (φ₀' + (q.1 - φ₀) / 2 ^ M) q.2 with hQ
  have hmem : ∀ q ∈ T, dynRay c q.1 (q.2 ^ (2 ^ M)) ∈ O := fun q hq => harc _ hq.1 _ (hpow hq.2.1) (hle hq.2.1 hq.2.2)
  have hPc : ContinuousOn P T := hGc.comp
    ((continuousOn_dynRay_of_mem hc).comp (f := fun q : ℝ × ℝ => (q.1, q.2 ^ (2 ^ M))) (by fun_prop) fun q hq => ⟨trivial, hpow hq.2.1⟩) hmem
  have hQc : ContinuousOn Q T :=
    (continuousOn_dynRay_of_mem hc).comp (f := fun q : ℝ × ℝ => (φ₀' + (q.1 - φ₀) / 2 ^ M, q.2)) (by fun_prop) fun q hq => ⟨trivial, hq.2.1⟩
  have hPQ : ∀ q ∈ T, (fc c)^[M] (P q) = (fc c)^[M] (Q q) := by
    intro q hq
    have h2 : (2 : ℝ) ^ M ≠ 0 := by positivity
    simp only [hP, hQ]
    rw [hG _ (hmem q hq), iterate_dynRay c M _ _ (by rw [hG1]; exact hq.2.1),
      show (2 : ℝ) ^ M * (φ₀' + (q.1 - φ₀) / 2 ^ M) = q.1 + i by rw [mul_add, hi, mul_div_cancel₀ _ h2]; ring, dynRay_angle]
  have hPd : ∀ q ∈ T, deriv ((fc c)^[M]) (P q) ≠ 0 := fun q hq => hGd _ (hmem q hq)
  -- the limits at the level `1`
  have hlimP : ∀ {φ : ℝ} {x : ℂ}, Lands c φ x → x ∈ O → Tendsto (fun τ : ℝ => P (φ, τ)) (𝓝[>] 1) (𝓝 (G x)) := fun h hx =>
    (hGc.continuousAt (hO.mem_nhds hx)).tendsto.comp (h.comp (tendsto_pow_nhdsGT_one M))
  have hlimQ : Tendsto (fun τ : ℝ => Q (φ₀, τ)) (𝓝[>] 1) (𝓝 (G ζ)) := by
    simp only [hQ, sub_self, zero_div, add_zero]; exact l₀'
  have hIoc : ∀ᶠ τ in 𝓝[>] (1 : ℝ), τ ∈ Ioc 1 τ₀ := Ioc_mem_nhdsGT hτ₀
  obtain ⟨μ, hμ, ρ, hρ, δ, hδ, hinj⟩ := iterate_injective_near (hGd ζ hζ)
  obtain ⟨τ, ⟨h1, h2⟩, h3⟩ := (((hlimP l₀ hζ).eventually (ball_mem_nhds _ hρ)).and (hlimQ.eventually (ball_mem_nhds _ hρ)) |>.and hIoc).exists
  have ht₀ : ((φ₀, τ) : ℝ × ℝ) ∈ T := ⟨left_mem_uIcc, h3⟩
  have key := eqOn_of_lift hTc hPc hQc hPQ hPd ht₀ (iterate_local_inverse_unique hμ (hinj c (by simpa using hδ))
    (mem_ball_iff_norm.1 h1).le (mem_ball_iff_norm.1 h2).le (hPQ _ ht₀))
  refine (hlimP l₁ hv).congr' ?_
  filter_upwards [hIoc] with τ hτ
  exact key (φ₁, τ) ⟨right_mem_uIcc, hτ⟩

end

end MLC.Quadratic
