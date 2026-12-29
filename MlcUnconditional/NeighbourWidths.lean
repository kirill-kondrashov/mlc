import MlcUnconditional.CompareCovers
import MlcUnconditional.PrimitiveTheorem

/-!
# The annular widths of the bushes of a primitive level

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Comparison of annular covers". No code of Kurik, no result of Jaswal.

* `near_preimage`: points whose images are near a compact set are near its preimage.
* `Nest.exists_root_cover`: the lift `S` of `Q` under the fold, where `Q` is the annular covering at the bush `K (next i)`; near `(0, ∞)` its values are near `K i`.
* `gen_next`: `l i ≤ l (next i)`, or `l i ≤ l (next i) ^ 2` if `c` is in `K (next i)`; here `l i` generates the dilations of the annular covering at `K i`.
* **`gen_all`**: `l i ≤ l j ^ 2` for all `i`, `j`.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ} {Δ Γ : Set ℂ} {k : ℕ} {K : Fin k → Set ℂ} {next : Fin k → Fin k}

/-- **Points whose images are near a compact set are near its preimage.** -/
lemma near_preimage {C : Set ℂ} (hC : IsCompact C) (hCn : C.Nonempty) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ w, infDist (fold ω c w) C < δ → infDist w (fold ω c ⁻¹' C) < ε := by
  have hfc := continuous_fold (ω := ω) (c := c)
  have hpn : (fold ω c ⁻¹' C).Nonempty := by
    obtain ⟨y, hy⟩ := hCn
    obtain ⟨z, rfl⟩ := exists_fold_eq (ω := ω) (c := c) y
    exact ⟨z, hy⟩
  have hcth : IsCompact (cthickening 1 C) := hC.cthickening
  have hth : ∀ {y : ℂ}, infDist y C ≤ 1 → y ∈ cthickening 1 C := fun h => by
    rw [mem_cthickening_iff, ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hCn) zero_le_one]; exact h
  set A : Set ℂ := fold ω c ⁻¹' cthickening 1 C ∩ {w | ε ≤ infDist w (fold ω c ⁻¹' C)} with hA
  have hAc : IsCompact A := (isCompact_preimage_fold hcth).inter_right (isClosed_le continuous_const (continuous_infDist_pt _))
  rcases A.eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun w hw => ?_⟩
    by_contra h
    have : w ∈ A := ⟨hth hw.le, not_lt.1 h⟩
    rw [h0] at this; exact this
  · obtain ⟨a, ha, hmin⟩ := hAc.exists_isMinOn h0 ((continuous_infDist_pt C).comp hfc).continuousOn
    have hpos : 0 < infDist (fold ω c a) C := by
      refine lt_of_le_of_ne infDist_nonneg fun h => ?_
      have h1 : fold ω c a ∈ C := (hC.isClosed.mem_iff_infDist_zero hCn).2 h.symm
      have h2 : ε ≤ infDist a (fold ω c ⁻¹' C) := ha.2
      rw [infDist_zero_of_mem (show a ∈ fold ω c ⁻¹' C from h1)] at h2; linarith
    refine ⟨min 1 (infDist (fold ω c a) C), lt_min one_pos hpos, fun w hw => ?_⟩
    by_contra h
    have h1 : w ∈ A := ⟨hth (hw.trans_le (min_le_left _ _)).le, not_lt.1 h⟩
    exact absurd (hmin h1) (not_le.2 (hw.trans_le (min_le_right _ _)))

lemma low_preconnected {θ : ℝ} : IsPreconnected {z | z ∈ upper ∧ arg z < θ} := by
  have e : (dilation (one_pos : (0 : ℝ) < 1)).onPlane = fun z => z := funext fun z => by rw [dilation_onPlane, ofReal_one, one_mul]
  have h : sector (dilation (one_pos : (0 : ℝ) < 1)) θ = {z | z ∈ upper ∧ arg z < θ} := by rw [sector, e]; exact image_id' _
  rw [← h]; exact isPreconnected_sector _ _

lemma low_nonempty {θ : ℝ} (hθ : 0 < θ) : ∃ z ∈ upper, arg z < θ := by
  obtain ⟨_, ⟨z, hz, -⟩⟩ := sector_nonempty (dilation (one_pos : (0 : ℝ) < 1)) hθ
  exact ⟨z, hz⟩

/-- If the critical value is not in the bush `K (next i)`, the bush `K i` and its image under the involution are disjoint. -/
lemma PrimCycle.disjoint_neg (H : PrimCycle ω c K next) {i : Fin k} (hc : c ∉ K (next i)) : Disjoint (K i) (foldNeg ω '' K i) := by
  refine (H.neg_or i).resolve_left fun h => ?_
  obtain ⟨I, h1, h2, h3⟩ := exists_two_islands (H.compact (next i)) (H.conn _) (H.full _) hc
  have h4 : fc c ⁻¹' K (next i) = ω '' K i := by
    have h5 := H.preimage i
    rw [h, union_self, preimage_fold] at h5
    rw [← h5, image_image]; simp
  rw [h3] at h4
  have hne : ∀ σ, (I σ).Nonempty := fun σ => by
    have : (fc c '' I σ).Nonempty := (h1 σ).2.2.2.1 ▸ H.nonempty _
    exact this.of_image
  have h5 : IsPreconnected (I true ∪ I false) := h4 ▸ (H.conn i).image _ ω.continuous.continuousOn
  obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 h5 _ _ (h1 true).1.isClosed (h1 false).1.isClosed subset_rfl (by
    obtain ⟨x, hx⟩ := hne true; exact ⟨x, .inl hx, hx⟩) (by obtain ⟨x, hx⟩ := hne false; exact ⟨x, .inr hx, hx⟩)
  exact disjoint_left.1 h2 hz.1 hz.2

/-- `S` goes to the set `A` near the positive half line. -/
def NearAt (S : ℂ → ℂ) (A : Set ℂ) : Prop := ∀ ε > 0, ∃ θ > 0, ∀ z ∈ upper, arg z < θ → infDist (S z) A < ε

/-- A continuous map of `A` to `B` takes maps that go to `A` to maps that go to `B`. -/
lemma NearAt.comp {S g : ℂ → ℂ} {A B : Set ℂ} (h : NearAt S A) (hA : IsCompact A) (hAn : A.Nonempty) (hg : Continuous g) (hAB : g '' A ⊆ B) (hBn : B.Nonempty) : NearAt (fun z => g (S z)) B := fun ε hε => by
  obtain ⟨δ, hδ, h1⟩ := hA.exists_thickening_subset_open ((isOpen_thickening (δ := ε) (E := B)).preimage hg) fun x hx => self_subset_thickening hε _ (hAB ⟨x, hx, rfl⟩)
  obtain ⟨θ, hθ, h2⟩ := h δ hδ
  exact ⟨θ, hθ, fun z hz hza => (mem_thickening_iff_infDist_lt hBn).1 (h1 ((mem_thickening_iff_infDist_lt hAn).2 (h2 z hz hza)))⟩

lemma NearAt.not_both {S : ℂ → ℂ} {A B : Set ℂ} (h : NearAt S A) (h' : NearAt S B) (hA : IsCompact A) (hAn : A.Nonempty) (hB : IsCompact B) (hBn : B.Nonempty) : ¬ Disjoint A B := fun hd => by
  obtain ⟨d, hd0, hdd⟩ := hd.exists_thickenings hA hB.isClosed
  obtain ⟨θ, hθ, h1⟩ := h d hd0
  obtain ⟨θ', hθ', h2⟩ := h' d hd0
  obtain ⟨z, hz, hza⟩ := low_nonempty (lt_min hθ hθ')
  exact disjoint_left.1 hdd ((mem_thickening_iff_infDist_lt hAn).2 (h1 z hz (hza.trans_le (min_le_left _ _)))) ((mem_thickening_iff_infDist_lt hBn).2 (h2 z hz (hza.trans_le (min_le_right _ _))))

/-- A continuous map that goes to the union of two disjoint compact sets goes to one of them. -/
lemma NearAt.or {S : ℂ → ℂ} {A B : Set ℂ} (hS : ContinuousOn S upper) (h : NearAt S (A ∪ B)) (hA : IsCompact A) (hAn : A.Nonempty) (hB : IsCompact B) (hBn : B.Nonempty) (hd : Disjoint A B) : NearAt S A ∨ NearAt S B := by
  obtain ⟨d, hd0, hdd⟩ := hd.exists_thickenings hA hB.isClosed
  have hu : ∀ {ε : ℝ} {w : ℂ}, infDist w (A ∪ B) < ε → w ∈ thickening ε A ∨ w ∈ thickening ε B := fun {ε w} h => by
    have h1 : w ∈ thickening ε (A ∪ B) := (mem_thickening_iff_infDist_lt (hAn.mono subset_union_left)).2 h
    rw [thickening_union] at h1; exact h1
  obtain ⟨θ₁, hθ₁, h1⟩ := h d hd0
  have hside := (low_preconnected.image S (hS.mono fun z hz => hz.1)).subset_or_subset isOpen_thickening isOpen_thickening hdd (by
    rintro _ ⟨z, hz, rfl⟩; exact hu (h1 z hz.1 hz.2))
  refine hside.imp (fun hs ε hε => ?_) fun hs ε hε => ?_ <;> obtain ⟨θ, hθ, h2⟩ := h (min ε d) (lt_min hε hd0) <;> refine ⟨min θ θ₁, lt_min hθ hθ₁, fun z hz hza => ?_⟩ <;> have h3 := hs ⟨z, ⟨hz, hza.trans_le (min_le_right _ _)⟩, rfl⟩ <;> have h4 := hu (h2 z hz (hza.trans_le (min_le_left _ _)))
  · exact ((mem_thickening_iff_infDist_lt hAn).1 (h4.resolve_right fun h5 => disjoint_left.1 hdd h3 (thickening_mono (min_le_right _ _) _ h5))).trans_le (min_le_left _ _)
  · exact ((mem_thickening_iff_infDist_lt hBn).1 (h4.resolve_left fun h5 => disjoint_left.1 hdd (thickening_mono (min_le_right _ _) _ h5) h3)).trans_le (min_le_left _ _)

variable {Q : ℂ → ℂ} {l : ℝ}

/-- Two lifts of the annular covering that differ by a dilation: the involution is constant. -/
lemma lift_dil_or {S : ℂ → ℂ} (hS : ContinuousOn S upper) {R : ℂ → ℂ} (hfS : ∀ z ∈ upper, fold ω c (S z) = R z) (hRc : ∀ z ∈ upper, R z ≠ c) (hl0 : 0 < l) (hRl : ∀ z ∈ upper, R (l * z) = R z) : (∀ z ∈ upper, S (l * z) = S z) ∨ ∀ z ∈ upper, S (l * z) = foldNeg ω (S z) := by
  have hdm : ∀ z ∈ upper, (l : ℂ) * z ∈ upper := fun z hz => dil_mem hl0 hz
  have h1 := (convex_halfSpace_im_gt 0).isPreconnected.eq_or_eq_neg_of_sq_eq (S := upper) (f := fun z => ω (S (l * z))) (g := fun z => ω (S z)) (ω.continuous.comp_continuousOn (hS.comp (by fun_prop) hdm)) (ω.continuous.comp_continuousOn hS) (fun z hz => by
    have h2 : fold ω c (S (l * z)) = fold ω c (S z) := by rw [hfS _ (hdm z hz), hfS z hz, hRl z hz]
    rw [fold, fold, fc_eq, fc_eq, add_left_inj] at h2; exact h2) (fun {z} hz h => hRc z hz (by rw [← hfS z hz, fold, h, fc_eq]; ring))
  refine h1.imp (fun h z hz => ω.injective (h hz)) fun h z hz => ?_
  have h3 : ω (S (l * z)) = -ω (S z) := h hz
  rw [foldNeg, ← h3, ω.symm_apply_apply]

/-- **The square root of the annular covering.** -/
theorem Nest.exists_root_cover (H : Nest ω c Δ Γ K next) {i : Fin k} (hQ : IsDiscCov Q (ball 0 1) (tsurf ω c Δ K 0)) (hl : RingEnd (Q ∘ uncayley) (tsurf ω c Δ K 0) (K (next i)) l) :
    ∃ S : ℂ → ℂ, DifferentiableOn ℂ S upper ∧ MapsTo S upper (tsurf ω c Δ K 0) ∧ NearAt S (K i) ∧ (∀ z ∈ upper, S (((l ^ 2 : ℝ) : ℂ) * z) = S z) ∧ (c ∉ K (next i) → ∀ z ∈ upper, S (l * z) = S z) := by
  have hl0 : 0 < l := one_pos.trans hl.one_lt
  have hRd : DifferentiableOn ℂ (Q ∘ uncayley) upper := hQ.halfPlane.1
  have hRm : MapsTo (Q ∘ uncayley) upper (tsurf ω c Δ K 0) := hQ.halfPlane.2.1
  have hRc : ∀ z ∈ upper, (Q ∘ uncayley) z ≠ c := fun z hz h => (hRm hz).2 (h ▸ H.cyc.crit)
  have hsc : IsSimplyConnected upper := MLC.Foundations.Riem.isSimplyConnected_of_convex (convex_halfSpace_im_gt 0) ⟨I, by simp [upper]⟩
  have hWo : IsOpen (fold ω c ⁻¹' tsurf ω c Δ K 0) := (H.isOpen_surf 0).preimage continuous_fold
  have hωW : DifferentiableOn ℂ ω (fold ω c ⁻¹' tsurf ω c Δ K 0) := H.holo_pre 0 0
  have hWY : fold ω c ⁻¹' tsurf ω c Δ K 0 ⊆ tsurf ω c Δ K 0 := fun z hz => ⟨H.tower.sub hz.1, fun h => hz.2 (H.cyc.mapsTo h)⟩
  have hdm : ∀ {z : ℂ}, z ∈ upper → (l : ℂ) * z ∈ upper := fun hz => dil_mem hl0 hz
  -- every root is a holomorphic lift
  have hroot : ∀ s : ℂ → ℂ, DifferentiableOn ℂ s upper → (∀ z ∈ upper, s z ^ 2 = (Q ∘ uncayley) z - c) → DifferentiableOn ℂ (fun z => ω.symm (s z)) upper ∧ ∀ z ∈ upper, fold ω c (ω.symm (s z)) = (Q ∘ uncayley) z := fun s s1 s2 => by
    have h1 : ∀ z ∈ upper, fold ω c (ω.symm (s z)) = (Q ∘ uncayley) z := fun z hz => by rw [fold, ω.apply_symm_apply, fc_eq, s2 z hz]; ring
    refine ⟨fun z hz => ?_, h1⟩
    have h3 := (hasDerivAt_symm hWo hωW (show ω.symm (s z) ∈ fold ω c ⁻¹' tsurf ω c Δ K 0 by show fold ω c (ω.symm (s z)) ∈ tsurf ω c Δ K 0; rw [h1 z hz]; exact hRm hz)).2
    rw [ω.apply_symm_apply] at h3
    exact (h3.comp z (s1.differentiableAt (isOpen_upper.mem_nhds hz)).hasDerivAt).differentiableAt.differentiableWithinAt
  have hnear : ∀ S : ℂ → ℂ, (∀ z ∈ upper, fold ω c (S z) = (Q ∘ uncayley) z) → NearAt S (fold ω c ⁻¹' K (next i)) := fun S h ε hε => by
    obtain ⟨δ, hδ, h1⟩ := near_preimage (ω := ω) (c := c) (H.cyc.compact (next i)) (H.cyc.nonempty _) hε
    obtain ⟨θ, hθ, h2⟩ := exists_low_near hl hδ
    exact ⟨θ, hθ, fun z hz hza => h1 _ (by rw [h z hz]; exact h2 z hz hza)⟩
  obtain ⟨s, s1, s2⟩ := MLC.Foundations.Riem.exists_sqrt_of_isSimplyConnected isOpen_upper hsc (hRd.sub_const c) fun z hz => sub_ne_zero.2 (hRc z hz)
  obtain ⟨S, t1, t2, t3⟩ : ∃ S : ℂ → ℂ, DifferentiableOn ℂ S upper ∧ (∀ z ∈ upper, fold ω c (S z) = (Q ∘ uncayley) z) ∧ NearAt S (K i) := by
    obtain ⟨a1, a2⟩ := hroot s s1 s2
    have hKc' : IsCompact (foldNeg ω '' K i) := (H.cyc.compact i).image continuous_foldNeg
    have hKn' : (foldNeg ω '' K i).Nonempty := (H.cyc.nonempty i).image _
    have h1 := hnear _ a2
    rw [H.cyc.preimage i] at h1
    rcases H.cyc.neg_or i with he | hd
    · rw [he, union_self] at h1; exact ⟨_, a1, a2, h1⟩
    rcases NearAt.or a1.continuousOn h1 (H.cyc.compact i) (H.cyc.nonempty i) hKc' hKn' hd with h2 | h2
    · exact ⟨_, a1, a2, h2⟩
    · obtain ⟨b1, b2⟩ := hroot (fun z => -s z) s1.neg fun z hz => by rw [neg_sq]; exact s2 z hz
      have h3 := h2.comp (g := foldNeg ω) hKc' hKn' continuous_foldNeg (B := K i) (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rw [foldNeg_foldNeg]; exact hz) (H.cyc.nonempty i)
      refine ⟨_, b1, b2, ?_⟩
      have e : (fun z => foldNeg ω (ω.symm (s z))) = fun z => ω.symm (-s z) := funext fun z => by rw [foldNeg, ω.apply_symm_apply]
      rw [e] at h3; exact h3
  have hsign := lift_dil_or t1.continuousOn t2 hRc hl0 hl.dil
  refine ⟨S, t1, fun z hz => hWY (by show fold ω c (S z) ∈ tsurf ω c Δ K 0; rw [t2 z hz]; exact hRm hz), t3, fun z hz => ?_, fun hc => hsign.resolve_right fun h => ?_⟩
  · have e : ((l ^ 2 : ℝ) : ℂ) * z = l * (l * z) := by push_cast; ring
    rw [e]
    rcases hsign with h | h
    · rw [h _ (hdm hz), h z hz]
    · rw [h _ (hdm hz), h z hz, foldNeg_foldNeg]
  · -- the two signs go to disjoint bushes
    have hKc' : IsCompact (foldNeg ω '' K i) := (H.cyc.compact i).image continuous_foldNeg
    have hKn' : (foldNeg ω '' K i).Nonempty := (H.cyc.nonempty i).image _
    have h1 : NearAt (fun z => S (l * z)) (K i) := fun ε hε => by
      obtain ⟨θ, hθ, h2⟩ := t3 ε hε
      exact ⟨θ, hθ, fun z hz hza => h2 _ (hdm hz) (by rw [arg_real_mul _ hl0]; exact hza)⟩
    have h2 : NearAt (fun z => S (l * z)) (foldNeg ω '' K i) := fun ε hε => by
      obtain ⟨θ, hθ, h3⟩ := t3.comp (g := foldNeg ω) (H.cyc.compact i) (H.cyc.nonempty i) continuous_foldNeg subset_rfl hKn' ε hε
      exact ⟨θ, hθ, fun z hz hza => by have := h3 z hz hza; dsimp only at this ⊢; rw [h z hz]; exact this⟩
    exact h1.not_both h2 (H.cyc.compact i) (H.cyc.nonempty i) hKc' hKn' (H.cyc.disjoint_neg hc)

variable {Pa : Fin k → ℂ → ℂ} {g : Fin k → ℝ}

/-- **The annular widths of a bush and its image.** -/
theorem gen_next (H : Nest ω c Δ Γ K next) (hYc : IsPreconnected (tsurf ω c Δ K 0)) (hcov : ∀ i, IsDiscCov (Pa i) (ball 0 1) (tsurf ω c Δ K 0)) (hl : ∀ i, RingEnd (Pa i ∘ uncayley) (tsurf ω c Δ K 0) (K i) (g i)) (hgen : ∀ i, IsGen (Pa i ∘ uncayley) (g i)) (i : Fin k) :
    g i ≤ g (next i) ^ 2 ∧ (c ∉ K (next i) → g i ≤ g (next i)) := by
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := H.exists_root_cover (hcov _) (hl (next i))
  have hY := H.isOpen_surf 0
  exact ⟨gen_le (hcov i) hY hYc (hl i) (hgen i) s1 s2 (one_lt_pow₀ (hl _).one_lt two_ne_zero) s4 s3, fun hc => gen_le (hcov i) hY hYc (hl i) (hgen i) s1 s2 (hl _).one_lt (s5 hc) s3⟩

/-- **The annular widths of all bushes are comparable.** -/
theorem gen_all (H : Nest ω c Δ Γ K next) (hYc : IsPreconnected (tsurf ω c Δ K 0)) (hcov : ∀ i, IsDiscCov (Pa i) (ball 0 1) (tsurf ω c Δ K 0)) (hl : ∀ i, RingEnd (Pa i ∘ uncayley) (tsurf ω c Δ K 0) (K i) (g i)) (hgen : ∀ i, IsGen (Pa i ∘ uncayley) (g i)) (i j : Fin k) :
    g i ≤ g j ^ 2 := by
  classical
  have hstep := gen_next H hYc hcov hl hgen
  have h1 : ∀ i, 1 < g i := fun i => (hl i).one_lt
  -- a way that does not meet the critical value
  have hfree : ∀ (n : ℕ) (i : Fin k), (∀ m, 1 ≤ m → m ≤ n → c ∉ K (next^[m] i)) → g i ≤ g (next^[n] i) := by
    intro n
    induction n with
    | zero => exact fun i _ => le_rfl
    | succ n ih =>
      intro i h
      rw [Function.iterate_succ_apply]
      exact ((hstep i).2 (h 1 le_rfl (by omega))).trans (ih (next i) fun m hm hmn => by
        have := h (m + 1) (by omega) (by omega); rwa [Function.iterate_succ_apply] at this)
  set n := Nat.find (H.orb i j) with hn
  have hnj : next^[n] i = j := Nat.find_spec (H.orb i j)
  by_cases hhit : ∃ m, 1 ≤ m ∧ m ≤ n ∧ c ∈ K (next^[m] i)
  · obtain ⟨m, hm1, hmn, hm⟩ := hhit
    -- the critical value is met only once
    have huniq : ∀ m', 1 ≤ m' → m' ≤ n → c ∈ K (next^[m'] i) → m' = m := by
      have key : ∀ a b, a < b → b ≤ n → next^[a] i ≠ next^[b] i := fun a b hab hbn e => by
        have h2 : next^[n - b + a] i = j := by rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply, Nat.sub_add_cancel hbn, hnj]
        exact absurd (Nat.find_min' (H.orb i j) h2) (not_le.2 (by omega))
      intro m' h1' h2' h3'
      have e : next^[m'] i = next^[m] i := by
        by_contra h; exact disjoint_left.1 (H.cyc.disj _ _ h) h3' hm
      rcases lt_trichotomy m' m with h | h | h
      · exact absurd e (key _ _ h hmn)
      · exact h
      · exact absurd e.symm (key _ _ h h2')
    obtain ⟨m, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    have a1 := hfree m i fun m' h2 h3 h4 => by have := huniq m' h2 (by omega) h4; omega
    have a2 := (hstep (next^[m] i)).1
    rw [← Function.iterate_succ_apply' next m i] at a2
    have a3 := hfree (n - (m + 1)) (next^[m + 1] i) fun m' h2 h3 h4 => by
      rw [← Function.iterate_add_apply] at h4
      have := huniq (m' + (m + 1)) (by omega) (by omega) h4; omega
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hmn, hnj] at a3
    have h0 : 0 < g (next^[m + 1] i) := one_pos.trans (h1 _)
    exact (a1.trans a2).trans (pow_le_pow_left₀ h0.le a3 2)
  · push Not at hhit
    have a1 := hfree n i hhit
    rw [hnj] at a1
    nlinarith [h1 j]

end

end MLC.Waves
