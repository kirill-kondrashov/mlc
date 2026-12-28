import MlcUnconditional.OuterLogs
import MlcUnconditional.PieceChains
import MlcUnconditional.WideClasses

/-!
# Logarithms along chains of pieces, and on systems of arcs

For stage 7 of `docs/plans/bounded_satellites.md`; the vertical arcs of `docs/independent`, Sections 10 and 11. No code of Kurik, no result of Jaswal.

* **`noTurn_of_pieces`**: if the logarithm of `z - x` does not turn along the pieces of a closed path between visits of a compact set, then it does not turn along the path. There may be infinitely many pieces.
* **`mem_outer_of_graph`**: a compact set of pairs `(z, w)` with `exp w = z - x`, one for each `z`, shows that `x` is in the outer component.
* `isCompact_graph`: the graph of the logarithm along an arc between two holes, together with the holes, is compact.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles MLC.Foundations

noncomputable section

variable {x : ℂ} {γ : ℝ → ℂ} {L : ℂ → ℂ} {V : Set ℂ}

/-- **A path whose pieces do not turn does not turn.** `V` is the compact set that is visited, `L` a branch of the logarithm near it. -/
theorem noTurn_of_pieces (hγ : ContinuousOn γ (Icc 0 1)) (hx : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ x) (hV : IsCompact V) (hL : LogBranch x V L) (h0 : γ 0 ∈ V) (h1 : γ 1 ∈ V)
    (hp : ∀ s u : ℝ, 0 ≤ s → s < u → u ≤ 1 → γ s ∈ V → γ u ∈ V → (∀ t ∈ Ioo s u, γ t ∉ V) → NoTurn x L L (piece γ s u)) : NoTurn x L L γ := by
  classical
  obtain ⟨O, hO, hVO, hLc, hLe⟩ := hL.near
  have h2pi := two_pi_I_ne_zero
  -- a logarithm along the path
  obtain ⟨lam, hlam, hlame⟩ : ∃ lam : ℝ → ℂ, ContinuousOn lam (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, exp (lam t) = γ t - x := by
    obtain ⟨G, hG⟩ := Wind.exists_continuous_log ⟨fun t : unitInterval => γ t - x, (continuousOn_iff_continuous_domRestrict.1 hγ).sub continuous_const⟩ fun t => sub_ne_zero.2 (hx t t.2)
    refine ⟨fun t => if h : t ∈ Icc (0 : ℝ) 1 then G ⟨t, h⟩ else 0, ?_, fun t ht => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have e : (Icc (0 : ℝ) 1).domRestrict (fun t => if h : t ∈ Icc (0 : ℝ) 1 then G ⟨t, h⟩ else 0) = G := funext fun t => by
        have ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := t.2
        show (if h : (t : ℝ) ∈ Icc (0 : ℝ) 1 then G ⟨t, h⟩ else 0) = G t
        rw [dite_eq_left ht]
      rw [e]; exact G.continuous
    · simp only [ht, dite_true]; exact hG ⟨t, ht⟩
  -- the difference to the branch at the visits
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ V → ∃ n : ℤ, lam t = L (γ t) + n * (2 * Real.pi * I) := fun t ht hV => by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((hlame t ht).trans (hLe _ (hVO hV)).symm)
    exact ⟨n, hn⟩
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.image_of_continuousOn hlam).isBounded.exists_norm_le
  obtain ⟨B₂, hB₂⟩ := (hV.image_of_continuousOn (hLc.mono hVO)).isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (B₁ + B₂)
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ V → ∀ n : ℤ, lam t = L (γ t) + n * (2 * Real.pi * I) → n ∈ Finset.Icc (-(N : ℤ)) N := fun t ht hV n hn => by
    have h3 : ‖(n : ℂ) * (2 * Real.pi * I)‖ ≤ B₁ + B₂ := by
      have e : (n : ℂ) * (2 * Real.pi * I) = lam t - L (γ t) := by rw [hn]; ring
      rw [e]; exact (norm_sub_le _ _).trans (add_le_add (hB₁ _ ⟨t, ht, rfl⟩) (hB₂ _ ⟨_, hV, rfl⟩))
    have h4 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by simp [Real.pi_pos.le]
    rw [norm_mul, h4, norm_intCast] at h3
    have h5 : |(n : ℝ)| ≤ N := by nlinarith [Real.pi_gt_three, abs_nonneg (n : ℝ)]
    rw [Finset.mem_Icc]
    have h6 := abs_le.1 h5
    constructor
    · have := h6.1; exact_mod_cast this
    · have := h6.2; exact_mod_cast this
  -- the visits, sorted by the difference
  set κ := Finset.Icc (-(N : ℤ)) N with hκ
  set J : κ → Set (ℂ × ℂ) := fun n => (fun z => (z, L z + (n : ℤ) * (2 * Real.pi * I))) '' V with hJ
  set Γ : ℝ → ℂ × ℂ := fun t => (γ t, lam t) with hΓ
  have hJmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ n : κ, Γ t ∈ J n ↔ γ t ∈ V ∧ lam t = L (γ t) + (n : ℤ) * (2 * Real.pi * I) := fun t _ n => by
    constructor
    · rintro ⟨z, hz, e⟩
      have e1 : z = γ t := congrArg Prod.fst e
      have e2 : L z + (n : ℤ) * (2 * Real.pi * I) = lam t := congrArg Prod.snd e
      subst e1; exact ⟨hz, e2.symm⟩
    · rintro ⟨h, e⟩; exact ⟨_, h, Prod.ext rfl e.symm⟩
  have hJU : ∀ t ∈ Icc (0 : ℝ) 1, Γ t ∈ ⋃ n, J n ↔ γ t ∈ V := fun t ht => by
    constructor
    · intro h; obtain ⟨n, hn⟩ := mem_iUnion.1 h; exact ((hJmem t ht n).1 hn).1
    · intro h
      obtain ⟨n, hn⟩ := hdiff t ht h
      exact mem_iUnion.2 ⟨⟨n, hbound t ht h n hn⟩, (hJmem t ht _).2 ⟨h, hn⟩⟩
  have hJc : ∀ n, IsClosed (J n) := fun n => (hV.image_of_continuousOn (continuousOn_id.prodMk ((hLc.mono hVO).add continuousOn_const))).isClosed
  have hJd : ∀ n n', n ≠ n' → Disjoint (J n) (J n') := fun n n' hne => disjoint_left.2 (by
    rintro _ ⟨z, -, rfl⟩ ⟨z', -, e⟩
    have e1 : z' = z := congrArg Prod.fst e
    have e2 : L z' + (n' : ℤ) * (2 * Real.pi * I) = L z + (n : ℤ) * (2 * Real.pi * I) := congrArg Prod.snd e
    rw [e1] at e2
    have e3 := mul_right_cancel₀ h2pi (add_left_cancel e2)
    exact hne (Subtype.ext (by exact_mod_cast e3.symm)))
  obtain ⟨n₀, hn₀⟩ := hdiff 0 ⟨le_rfl, zero_le_one⟩ h0
  obtain ⟨n₁, hn₁⟩ := hdiff 1 ⟨zero_le_one, le_rfl⟩ h1
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  -- between two visits the difference does not change
  have hgap : ∀ s u (c c' : κ), 0 ≤ s → s < u → u ≤ 1 → Γ s ∈ J c → Γ u ∈ J c' → (∀ t ∈ Ioo s u, Γ t ∉ ⋃ n, J n) → ¬ False → c = c' := by
    intro s u c c' h0 hsu hu1 hc hc' hg _
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨h0, hsu.le.trans hu1⟩
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨h0.trans hsu.le, hu1⟩
    obtain ⟨hsV, es⟩ := (hJmem s hsI c).1 hc
    obtain ⟨huV, eu⟩ := (hJmem u huI c').1 hc'
    obtain ⟨M, M1, M2, M3, M4⟩ := hp s u h0 hsu hu1 hsV huV fun t ht h => hg t ht ((hJU t ⟨h0.trans ht.1.le, ht.2.le.trans hu1⟩).2 h)
    have hpos : 0 < u - s := sub_pos.2 hsu
    have hA : ∀ t ∈ Icc (0 : ℝ) 1, s + (u - s) * t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hlp : ContinuousOn (fun t => lam (s + (u - s) * t)) (Icc 0 1) := hlam.comp (by fun_prop) hA
    have hgp : ContinuousOn (piece γ s u) (Icc 0 1) := hγ.comp (by fun_prop) hA
    have hpre : PreconnectedSpace (Ioo (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    obtain ⟨n, hn⟩ := Wind.continuous_log_unique (continuousOn_iff_continuous_domRestrict.1 (hlp.mono Ioo_subset_Icc_self)) (continuousOn_iff_continuous_domRestrict.1 M1) fun t : Ioo (0 : ℝ) 1 => by
      show exp (lam (s + (u - s) * t)) = exp (M t)
      rw [M2 t t.2, hlame _ (hA t (Ioo_subset_Icc_self t.2))]; rfl
    have hn' : ∀ t ∈ Ioo (0 : ℝ) 1, lam (s + (u - s) * t) = M t + n * (2 * Real.pi * I) := fun t ht => hn ⟨t, ht⟩
    -- the limits at the two ends
    have hlim : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc 0 1) → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := fun {f} hf => (hf 0 ⟨le_rfl, zero_le_one⟩).mono_left (by
      rw [← nhdsWithin_Ioo_eq_nhdsGT (one_pos : (0 : ℝ) < 1)]; exact nhdsWithin_mono _ Ioo_subset_Icc_self)
    have hLat : ∀ v ∈ V, ContinuousAt L v := fun v hv => hLc.continuousAt (hO.mem_nhds (hVO hv))
    have hrevI : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have q1 : lam s = L (γ s) + n * (2 * Real.pi * I) := by
      have a1 := hlim hlp
      have a2 := hlim hgp
      simp only [mul_zero, add_zero] at a1
      have a3 : piece γ s u 0 = γ s := by simp [piece]
      rw [a3] at a2
      have a4 := ((hLat _ hsV).tendsto.comp a2).add_const ((n : ℂ) * (2 * Real.pi * I))
      refine tendsto_nhds_unique a1 (a4.congr' ?_)
      filter_upwards [M3, hI] with t ht ht1
      rw [hn' t ht1, ht]; rfl
    have q2 : lam u = L (γ u) + n * (2 * Real.pi * I) := by
      have a1 := hlim (hlp.comp (by fun_prop : ContinuousOn (fun t : ℝ => 1 - t) (Icc 0 1)) hrevI)
      have a2 := hlim (hgp.comp (by fun_prop : ContinuousOn (fun t : ℝ => 1 - t) (Icc 0 1)) hrevI)
      have a3 : (piece γ s u ∘ fun t : ℝ => 1 - t) 0 = γ u := by simp [piece]
      have a5 : ((fun t => lam (s + (u - s) * t)) ∘ fun t : ℝ => 1 - t) 0 = lam u := by simp
      rw [a3] at a2; rw [a5] at a1
      have a4 := ((hLat _ huV).tendsto.comp a2).add_const ((n : ℂ) * (2 * Real.pi * I))
      refine tendsto_nhds_unique a1 (a4.congr' ?_)
      filter_upwards [M4, hI] with t ht ht1
      show L (piece γ s u (1 - t)) + _ = lam (s + (u - s) * (1 - t))
      rw [hn' _ (mem_rev ht1)]
      have ht' : M (1 - t) = L (piece γ s u (1 - t)) := ht
      rw [ht']
    have r1 := mul_right_cancel₀ h2pi (add_left_cancel (es.symm.trans q1))
    have r2 := mul_right_cancel₀ h2pi (add_left_cancel (eu.symm.trans q2))
    exact Subtype.ext (by exact_mod_cast r1.trans r2.symm)
  -- so it is the same at the two ends
  have hΓc : ContinuousOn Γ (Icc 0 1) := hγ.prodMk hlam
  obtain ⟨l, hl⟩ := exists_chain (N := fun _ _ => False) (η := 1) hΓc hJc hJd (b := ⟨n₁, hbound 1 ⟨zero_le_one, le_rfl⟩ h1 n₁ hn₁⟩) ((hJmem 1 ⟨zero_le_one, le_rfl⟩ _).2 ⟨h1, hn₁⟩) hgap one_pos (fun _ _ _ _ _ h => h.elim)
    (z := 0) ⟨le_rfl, zero_le_one⟩ (a := ⟨n₀, hbound 0 ⟨le_rfl, zero_le_one⟩ h0 n₀ hn₀⟩) ((hJmem 0 ⟨le_rfl, zero_le_one⟩ _).2 ⟨h0, hn₀⟩)
  have hnn : n₀ = n₁ := by
    cases hl with
    | nil => rfl
    | cons _ _ _ _ _ _ h _ => exact h.elim
  -- near the ends it is constant, since the branch is continuous
  have hend : ∀ {β μ : ℝ → ℂ}, ContinuousOn β (Icc 0 1) → ContinuousOn μ (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, exp (μ t) = β t - x) → β 0 ∈ V → μ 0 = L (β 0) + n₀ * (2 * Real.pi * I) → ∀ᶠ t in 𝓝[>] (0 : ℝ), μ t - n₀ * (2 * Real.pi * I) = L (β t) := by
    intro β μ hβ hμ he hb e0
    have hlim : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc 0 1) → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := fun {f} hf => (hf 0 ⟨le_rfl, zero_le_one⟩).mono_left (by
      rw [← nhdsWithin_Ioo_eq_nhdsGT (one_pos : (0 : ℝ) < 1)]; exact nhdsWithin_mono _ Ioo_subset_Icc_self)
    have b1 := hlim hβ
    have b2 := (hLc.continuousAt (hO.mem_nhds (hVO hb))).tendsto.comp b1
    have b3 : Tendsto (fun t => μ t - n₀ * (2 * Real.pi * I) - L (β t)) (𝓝[>] 0) (𝓝 0) := by
      have := ((hlim hμ).sub_const ((n₀ : ℂ) * (2 * Real.pi * I))).sub b2
      rw [e0] at this; simpa using this
    have b4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), β t ∈ O := b1.eventually (hO.mem_nhds (hVO hb))
    filter_upwards [b3.eventually (ball_mem_nhds (0 : ℂ) one_pos), b4, hI] with t t1 t2 t3
    have t4 : exp (μ t - n₀ * (2 * Real.pi * I)) = exp (L (β t)) := by rw [exp_sub, exp_int_mul_two_pi_mul_I, div_one, he t (Ioo_subset_Icc_self t3), hLe _ t2]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 t4
    have t5 : ‖(n : ℂ) * (2 * Real.pi * I)‖ < 1 := by
      have e : (n : ℂ) * (2 * Real.pi * I) = μ t - n₀ * (2 * Real.pi * I) - L (β t) := by rw [hn]; ring
      rw [e]; exact mem_ball_zero_iff.1 t1
    have h4 : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by simp [Real.pi_pos.le]
    rw [norm_mul, h4, norm_intCast] at t5
    have t6 : |(n : ℝ)| < 1 := by nlinarith [Real.pi_gt_three, abs_nonneg (n : ℝ)]
    have t7 : n = 0 := by have : |n| < 1 := by exact_mod_cast t6
                          exact Int.abs_lt_one_iff.1 this
    rw [hn, t7]; simp
  refine ⟨fun t => lam t - n₀ * (2 * Real.pi * I), (hlam.mono Ioo_subset_Icc_self).sub continuousOn_const, fun t ht => by rw [exp_sub, exp_int_mul_two_pi_mul_I, div_one, hlame t (Ioo_subset_Icc_self ht)], hend hγ hlam hlame h0 hn₀, ?_⟩
  have hrevI : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact hend (β := rev γ) (μ := rev lam) (hγ.comp (by fun_prop) hrevI) (hlam.comp (by fun_prop) hrevI) (fun t ht => hlame _ (hrevI ht)) (by simpa [rev] using h1) (by rw [hnn]; simpa [rev] using hn₁)

/-- **A compact graph of a logarithm** puts the point into the outer component. -/
theorem mem_outer_of_graph {G : Set (ℂ × ℂ)} (hG : IsCompact G) (hi : InjOn Prod.fst G) (he : ∀ q ∈ G, exp q.2 = q.1 - x) : x ∈ outer (Prod.fst '' G) := by
  classical
  set T := (Prod.fst : ℂ × ℂ → ℂ) '' G with hT
  have hTc : IsCompact T := hG.image continuous_fst
  choose! g hg using fun z (hz : z ∈ T) => hz
  have hcl : ContinuousOn g T := by
    -- the inverse of a continuous injective map of a compact set
    have : CompactSpace G := isCompact_iff_compactSpace.1 hG
    have hemb : IsClosedEmbedding fun q : G => (q : ℂ × ℂ).1 := (continuous_fst.comp continuous_subtype_val).isClosedEmbedding fun q q' h => Subtype.ext (hi q.2 q'.2 h)
    rw [continuousOn_iff_continuous_domRestrict]
    have hgG : ∀ z : T, g z ∈ G := fun z => (hg z z.2).1
    have h1 : Continuous fun z : T => (⟨g z, hgG z⟩ : G) := by
      rw [hemb.isInducing.continuous_iff]
      have e : ((fun q : G => (q : ℂ × ℂ).1) ∘ fun z : T => (⟨g z, hgG z⟩ : G)) = Subtype.val := funext fun z => (hg z z.2).2
      rw [e]; exact continuous_subtype_val
    exact continuous_subtype_val.comp h1
  refine mem_outer_of_log hTc (fun hx => ?_) (L := fun z => (g z).2) (continuous_snd.comp_continuousOn hcl) fun z hz => by rw [he _ (hg z hz).1, (hg z hz).2]
  have h1 := he _ (hg x hx).1
  rw [(hg x hx).2, sub_self] at h1; exact exp_ne_zero _ h1

/-- **The graph of a logarithm along an arc** between two compact sets, with these sets. -/
theorem isCompact_graph {A B : Set ℂ} (hA : IsCompact A) (hAn : A.Nonempty) (hB : IsCompact B) (hBn : B.Nonempty) (hAL : LogBranch x A L) (hBL : LogBranch x B L) {Y : Set ℂ} (hYb : Bornology.IsBounded Y) (hγ : IsPath Y A B γ) {lam : ℝ → ℂ} (h1 : ContinuousOn lam (Ioo 0 1))
    (h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), lam t = L (γ t)) (h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), rev lam t = L (rev γ t)) :
    IsCompact ((fun t => (γ t, lam t)) '' Ioo 0 1 ∪ (fun z => (z, L z)) '' (A ∪ B)) := by
  have hgr : ∀ {A : Set ℂ}, IsCompact A → LogBranch x A L → IsCompact ((fun z => (z, L z)) '' A) := fun {A} hA hAL => by
    obtain ⟨O, -, hAO, hc, -⟩ := hAL.near
    exact hA.image_of_continuousOn (continuousOn_id.prodMk (hc.mono hAO))
  have hab : IsCompact ((fun z => (z, L z)) '' (A ∪ B)) := by rw [image_union]; exact (hgr hA hAL).union (hgr hB hBL)
  -- a sequence of times that tends to an end
  have hend : ∀ {β μ : ℝ → ℂ} {A : Set ℂ}, IsCompact A → A.Nonempty → LogBranch x A L → MapsTo β (Ioo 0 1) Y → Tendsto (fun t => infDist (β t) A) (𝓝[>] 0) (𝓝 0) → (∀ᶠ t in 𝓝[>] (0 : ℝ), μ t = L (β t)) → ∀ u : ℕ → ℝ, (∀ n, u n ∈ Ioo (0 : ℝ) 1) → Tendsto u atTop (𝓝 0) →
      ∃ z ∈ A, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => (β (u (φ n)), μ (u (φ n)))) atTop (𝓝 (z, L z)) := by
    intro β μ A hA hAn hAL hm hl hμ u hu hu0
    have hu0' : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hu0, .of_forall fun n => (hu n).1⟩
    obtain ⟨z, -, φ, hφ, hz⟩ := tendsto_subseq_of_bounded hYb (x := fun n => β (u n)) fun n => hm (hu n)
    have hzA : z ∈ A := (hA.isClosed.mem_iff_infDist_zero hAn).2 (tendsto_nhds_unique (((continuous_infDist_pt A).tendsto z).comp hz) ((hl.comp hu0').comp hφ.tendsto_atTop))
    obtain ⟨O, hO, hAO, hc, -⟩ := hAL.near
    refine ⟨z, hzA, φ, hφ, hz.prodMk_nhds ((((hc.continuousAt (hO.mem_nhds (hAO hzA))).tendsto.comp hz)).congr' ?_)⟩
    filter_upwards [hφ.tendsto_atTop.eventually (hu0'.eventually hμ)] with n hn using hn.symm
  refine IsSeqCompact.isCompact fun q hq => ?_
  by_cases hfr : ∃ᶠ n in atTop, q n ∈ (fun z => (z, L z)) '' (A ∪ B)
  · obtain ⟨φ, hφ, h4⟩ := Filter.extraction_of_frequently_atTop hfr
    obtain ⟨w, hw, ψ, hψ, h5⟩ := hab.tendsto_subseq h4
    exact ⟨w, .inr hw, φ ∘ ψ, hφ.comp hψ, h5⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.not_frequently.1 hfr)
  have hpath : ∀ n, q (n + N) ∈ (fun t => (γ t, lam t)) '' Ioo (0 : ℝ) 1 := fun n => (hq _).resolve_right (hN _ (by omega))
  choose t ht htq using hpath
  have hshift : StrictMono fun n : ℕ => n + N := fun a b hab => Nat.add_lt_add_right hab N
  obtain ⟨s, hs, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq fun n => Ioo_subset_Icc_self (ht n)
  rcases eq_or_lt_of_le hs.1 with h | h
  · obtain ⟨z, hz, ψ, hψ, hl⟩ := hend hA hAn hAL hγ.maps hγ.first h2 (fun n => t (φ n)) (fun n => ht _) (by rw [h]; exact hlim)
    exact ⟨_, .inr ⟨z, .inl hz, rfl⟩, _, hshift.comp (hφ.comp hψ), hl.congr fun n => htq _⟩
  rcases eq_or_lt_of_le hs.2 with h' | h'
  · obtain ⟨z, hz, ψ, hψ, hl⟩ := hend (β := rev γ) (μ := rev lam) hB hBn hBL (fun t ht => hγ.maps (mem_rev ht)) hγ.last h3 (fun n => 1 - t (φ n)) (fun n => mem_rev (ht _)) (by
      have := hlim.const_sub 1; rw [h', sub_self] at this; exact this)
    refine ⟨_, .inr ⟨z, .inr hz, rfl⟩, _, hshift.comp (hφ.comp hψ), hl.congr fun n => ?_⟩
    simp only [rev, sub_sub_cancel]; exact htq _
  · exact ⟨_, .inl ⟨s, ⟨h, h'⟩, rfl⟩, _, hshift.comp hφ, (((hγ.cont.prodMk h1).continuousAt (Ioo_mem_nhds h h')).tendsto.comp hlim).congr fun n => htq _⟩

end

end MLC.Waves
