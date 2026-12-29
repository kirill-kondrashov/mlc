import MlcUnconditional.CompareCovers
import MlcUnconditional.PrimitiveTheorem
import MlcUnconditional.AmplificationDynamics

/-!
# The annular widths of the bushes of a primitive level

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Comparison of annular covers". No code of Kurik, no result of Jaswal.

* `near_preimage`: points whose images are near a compact set are near its preimage.
* `exists_root_cover`: the square root `S` of `Q - c`, where `Q` is the annular covering at the bush `K (next i)`; near `(0, ∞)` its values are near `K i`.
* `gen_next`: `l i ≤ l (next i)`, or `l i ≤ l (next i) ^ 2` if `c` is in `K (next i)`; here `l i` generates the dilations of the annular covering at `K i`.
* **`gen_all`**: `l i ≤ l j ^ 2` for all `i`, `j`.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

variable {c : ℂ} {k : ℕ} {K : Fin k → Set ℂ} {next : Fin k → Fin k}

/-- **Points whose images are near a compact set are near its preimage.** -/
lemma near_preimage {C : Set ℂ} (hC : IsCompact C) (hCn : C.Nonempty) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ w, infDist (fc c w) C < δ → infDist w (fc c ⁻¹' C) < ε := by
  have hfc := continuous_fc' c
  have hpn : (fc c ⁻¹' C).Nonempty := by
    obtain ⟨y, hy⟩ := hCn
    obtain ⟨z, rfl⟩ := exists_fc_eq c y
    exact ⟨z, hy⟩
  have hcth : IsCompact (cthickening 1 C) := hC.cthickening
  have hth : ∀ {y : ℂ}, infDist y C ≤ 1 → y ∈ cthickening 1 C := fun h => by
    rw [mem_cthickening_iff, ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hCn) zero_le_one]; exact h
  set A : Set ℂ := fc c ⁻¹' cthickening 1 C ∩ {w | ε ≤ infDist w (fc c ⁻¹' C)} with hA
  have hAc : IsCompact A := (MLC.Covering.isCompact_preimage_fc hcth).inter_right (isClosed_le continuous_const (continuous_infDist_pt _))
  rcases A.eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun w hw => ?_⟩
    by_contra h
    have : w ∈ A := ⟨hth hw.le, not_lt.1 h⟩
    rw [h0] at this; exact this
  · obtain ⟨a, ha, hmin⟩ := hAc.exists_isMinOn h0 ((continuous_infDist_pt C).comp hfc).continuousOn
    have hpos : 0 < infDist (fc c a) C := by
      refine lt_of_le_of_ne infDist_nonneg fun h => ?_
      have h1 : fc c a ∈ C := (hC.isClosed.mem_iff_infDist_zero hCn).2 h.symm
      have h2 : ε ≤ infDist a (fc c ⁻¹' C) := ha.2
      rw [infDist_zero_of_mem (show a ∈ fc c ⁻¹' C from h1)] at h2; linarith
    refine ⟨min 1 (infDist (fc c a) C), lt_min one_pos hpos, fun w hw => ?_⟩
    by_contra h
    have h1 : w ∈ A := ⟨hth (hw.trans_le (min_le_left _ _)).le, not_lt.1 h⟩
    exact absurd (hmin h1) (not_le.2 (hw.trans_le (min_le_right _ _)))

/-- The preimages of the surface are in the surface. -/
lemma PrimCycle.mem_surface (H : PrimCycle (Homeomorph.refl ℂ) c K next) {w : ℂ} (hw : fc c w ∈ surface c K 1) : w ∈ surface c K 1 := by
  refine ⟨?_, fun h => hw.2 (H.mapsTo h)⟩
  have h1 : green_function c (fc c w) < 1 := hw.1
  rw [green_function_functional_eq] at h1
  show green_function c w < 1
  linarith

lemma low_preconnected {θ : ℝ} : IsPreconnected {z | z ∈ upper ∧ arg z < θ} := by
  have e : (dilation (one_pos : (0 : ℝ) < 1)).onPlane = fun z => z := funext fun z => by rw [dilation_onPlane, ofReal_one, one_mul]
  have h : sector (dilation (one_pos : (0 : ℝ) < 1)) θ = {z | z ∈ upper ∧ arg z < θ} := by rw [sector, e]; exact image_id' _
  rw [← h]; exact isPreconnected_sector _ _

lemma low_nonempty {θ : ℝ} (hθ : 0 < θ) : ∃ z ∈ upper, arg z < θ := by
  obtain ⟨_, ⟨z, hz, -⟩⟩ := sector_nonempty (dilation (one_pos : (0 : ℝ) < 1)) hθ
  exact ⟨z, hz⟩

/-- The preimage of a bush under the polynomial. -/
lemma PrimCycle.preimage_fc (H : PrimCycle (Homeomorph.refl ℂ) c K next) (i : Fin k) : fc c ⁻¹' K (next i) = K i ∪ (fun z => -z) '' K i := H.preimage i

/-- If the critical value is not in the bush `K (next i)`, the bush `K i` and its negative are disjoint. -/
lemma PrimCycle.disjoint_neg (H : PrimCycle (Homeomorph.refl ℂ) c K next) {i : Fin k} (hc : c ∉ K (next i)) : Disjoint (K i) ((fun z => -z) '' K i) := by
  have hng : (fun z => -z) '' K i = K i ∨ Disjoint (K i) ((fun z => -z) '' K i) := H.neg_or i
  refine hng.resolve_left fun h => ?_
  obtain ⟨I, h1, h2, h3⟩ := exists_two_islands (H.compact (next i)) (H.conn _) (H.full _) hc
  have h4 := H.preimage_fc i
  rw [h, union_self, h3] at h4
  have hne : ∀ σ, (I σ).Nonempty := fun σ => by
    have : (fc c '' I σ).Nonempty := (h1 σ).2.2.2.1 ▸ H.nonempty _
    exact this.of_image
  have h5 : IsPreconnected (I true ∪ I false) := h4 ▸ H.conn i
  obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 h5 _ _ (h1 true).1.isClosed (h1 false).1.isClosed subset_rfl (by
    obtain ⟨x, hx⟩ := hne true; exact ⟨x, .inl hx, hx⟩) (by obtain ⟨x, hx⟩ := hne false; exact ⟨x, .inr hx, hx⟩)
  exact disjoint_left.1 h2 hz.1 hz.2

variable {Q : ℂ → ℂ} {l : ℝ}

/-- **The square root of the annular covering.** -/
theorem exists_root_cover (H : PrimCycle (Homeomorph.refl ℂ) c K next) {i : Fin k} (hQ : IsDiscCov Q (ball 0 1) (surface c K 1)) (hl : RingEnd (Q ∘ uncayley) (surface c K 1) (K (next i)) l) :
    ∃ S : ℂ → ℂ, DifferentiableOn ℂ S upper ∧ MapsTo S upper (surface c K 1) ∧ (∀ ε > 0, ∃ θ > 0, ∀ z ∈ upper, arg z < θ → infDist (S z) (K i) < ε) ∧ (∀ z ∈ upper, S (((l ^ 2 : ℝ) : ℂ) * z) = S z) ∧ (c ∉ K (next i) → ∀ z ∈ upper, S (l * z) = S z) := by
  have hl0 : 0 < l := one_pos.trans hl.one_lt
  have hRd : DifferentiableOn ℂ (Q ∘ uncayley) upper := hQ.halfPlane.1
  have hRm : MapsTo (Q ∘ uncayley) upper (surface c K 1) := hQ.halfPlane.2.1
  have hsc : IsSimplyConnected upper := MLC.Foundations.Riem.isSimplyConnected_of_convex (convex_halfSpace_im_gt 0) ⟨I, by simp [upper]⟩
  have hne0 : ∀ z ∈ upper, (Q ∘ uncayley) z - c ≠ 0 := fun z hz h => (hRm hz).2 (by rw [sub_eq_zero.1 h]; exact H.crit)
  obtain ⟨S, s1, s2⟩ := MLC.Foundations.Riem.exists_sqrt_of_isSimplyConnected isOpen_upper hsc (hRd.sub_const c) hne0
  have s3 : ∀ z ∈ upper, fc c (S z) = (Q ∘ uncayley) z := fun z hz => by rw [fc_eq, s2 z hz]; ring
  have s4 : ∀ z ∈ upper, S z ≠ 0 := fun z hz h => hne0 z hz (by rw [← s2 z hz, h]; ring)
  have hdm : ∀ {z : ℂ}, z ∈ upper → (l : ℂ) * z ∈ upper := fun hz => dil_mem hl0 hz
  -- the sign is constant
  have s5 : (∀ z ∈ upper, S (l * z) = S z) ∨ ∀ z ∈ upper, S (l * z) = -S z := by
    have h1 : ∀ z ∈ upper, S (l * z) = S z ∨ S (l * z) = -S z := fun z hz => sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [s2 _ (hdm hz), s2 z hz]; exact congrArg (· - c) (hl.dil z hz))
    set f : ℂ → ℂ := fun z => S (l * z) / S z with hf
    have hfc : ContinuousOn f upper := (s1.continuousOn.comp (by fun_prop) fun z hz => hdm hz).div s1.continuousOn s4
    have hconn : IsPreconnected (f '' upper) := (convex_halfSpace_im_gt 0).isPreconnected.image f hfc
    have hsub : f '' upper ⊆ {1} ∪ {-1} := by
      rintro _ ⟨z, hz, rfl⟩
      rcases h1 z hz with h | h
      · exact .inl (by show S (l * z) / S z = 1; rw [h, div_self (s4 z hz)])
      · exact .inr (by show S (l * z) / S z = -1; rw [h, neg_div, div_self (s4 z hz)])
    have hd : Disjoint ({1} : Set ℂ) {-1} := by rw [disjoint_singleton]; norm_num
    have hd' := isPreconnected_closed_iff.1 hconn {1} {-1} isClosed_singleton isClosed_singleton hsub
    by_cases h2 : (f '' upper ∩ {1}).Nonempty
    · left; intro z hz
      rcases hsub ⟨z, hz, rfl⟩ with h | h
      · exact (div_eq_one_iff_eq (s4 z hz)).1 h
      · obtain ⟨y, -, hy⟩ := hd' h2 ⟨_, ⟨z, hz, rfl⟩, h⟩
        exact absurd hy.2 (disjoint_left.1 hd hy.1)
    · right; intro z hz
      exact (h1 z hz).resolve_left fun h => h2 ⟨1, ⟨z, hz, by show S (l * z) / S z = 1; rw [h, div_self (s4 z hz)]⟩, rfl⟩
  have s6 : ∀ z ∈ upper, S (((l ^ 2 : ℝ) : ℂ) * z) = S z := fun z hz => by
    have e : ((l ^ 2 : ℝ) : ℂ) * z = l * (l * z) := by push_cast; ring
    rw [e]
    rcases s5 with h | h
    · rw [h _ (hdm hz), h z hz]
    · rw [h _ (hdm hz), h z hz, neg_neg]
  -- near the ray the values are near the preimage of the bush
  have s7 : ∀ ε > 0, ∃ θ > 0, ∀ z ∈ upper, arg z < θ → infDist (S z) (fc c ⁻¹' K (next i)) < ε := fun ε hε => by
    obtain ⟨δ, hδ, h1⟩ := near_preimage (c := c) (H.compact (next i)) (H.nonempty _) hε
    obtain ⟨θ, hθ, h2⟩ := exists_low_near hl hδ
    exact ⟨θ, hθ, fun z hz hza => h1 _ (by rw [s3 z hz]; exact h2 z hz hza)⟩
  have hmem : ∀ {S' : ℂ → ℂ}, (∀ z ∈ upper, fc c (S' z) = (Q ∘ uncayley) z) → MapsTo S' upper (surface c K 1) := fun h z hz => H.mem_surface (by rw [h z hz]; exact hRm hz)
  by_cases hc : c ∈ K (next i)
  · have e : fc c ⁻¹' K (next i) = K i := (H.prim i hc).antisymm fun z hz => H.image i ▸ mem_image_of_mem _ hz
    rw [e] at s7
    exact ⟨S, s1, hmem s3, s7, s6, fun h => absurd hc h⟩
  -- two islands
  have hd := H.disjoint_neg hc
  set K' : Set ℂ := (fun z => -z) '' K i with hK'
  have hKc' : IsCompact K' := (H.compact i).image continuous_neg
  have hKn' : K'.Nonempty := (H.nonempty i).image _
  obtain ⟨d, hd0, hdd⟩ := hd.exists_thickenings (H.compact i) hKc'.isClosed
  have hu : ∀ {ε : ℝ} {w : ℂ}, infDist w (fc c ⁻¹' K (next i)) < ε → infDist w (K i) < ε ∨ infDist w K' < ε := fun {ε w} h => by
    rw [H.preimage_fc i] at h
    obtain ⟨y, hy, hyw⟩ := (infDist_lt_iff ((H.nonempty i).mono subset_union_left)).1 h
    rcases hy with hy | hy
    · exact .inl ((infDist_le_dist_of_mem hy).trans_lt hyw)
    · exact .inr ((infDist_le_dist_of_mem hy).trans_lt hyw)
  obtain ⟨θ₁, hθ₁, h1⟩ := s7 d hd0
  have hside : S '' {z | z ∈ upper ∧ arg z < θ₁} ⊆ thickening d (K i) ∨ S '' {z | z ∈ upper ∧ arg z < θ₁} ⊆ thickening d K' := by
    refine (low_preconnected.image S (s1.continuousOn.mono fun z hz => hz.1)).subset_or_subset isOpen_thickening isOpen_thickening hdd ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (hu (h1 z hz.1 hz.2)).imp (fun h => (mem_thickening_iff_infDist_lt (H.nonempty i)).2 h) fun h => (mem_thickening_iff_infDist_lt hKn').2 h
  -- a root with values near `K i`
  have key : ∀ S' : ℂ → ℂ, DifferentiableOn ℂ S' upper → (∀ z ∈ upper, fc c (S' z) = (Q ∘ uncayley) z) → (∀ ε > 0, ∃ θ > 0, ∀ z ∈ upper, arg z < θ → infDist (S' z) (fc c ⁻¹' K (next i)) < ε) → (∀ z ∈ upper, S' (((l ^ 2 : ℝ) : ℂ) * z) = S' z) →
      ((∀ z ∈ upper, S' (l * z) = S' z) ∨ ∀ z ∈ upper, S' (l * z) = -S' z) → S' '' {z | z ∈ upper ∧ arg z < θ₁} ⊆ thickening d (K i) →
      ∃ S : ℂ → ℂ, DifferentiableOn ℂ S upper ∧ MapsTo S upper (surface c K 1) ∧ (∀ ε > 0, ∃ θ > 0, ∀ z ∈ upper, arg z < θ → infDist (S z) (K i) < ε) ∧ (∀ z ∈ upper, S (((l ^ 2 : ℝ) : ℂ) * z) = S z) ∧ (c ∉ K (next i) → ∀ z ∈ upper, S (l * z) = S z) := by
    intro S' t1 t2 t3 t4 t5 t6
    refine ⟨S', t1, hmem t2, fun ε hε => ?_, t4, fun _ => t5.resolve_right fun h => ?_⟩
    · obtain ⟨θ, hθ, h2⟩ := t3 (min ε d) (lt_min hε hd0)
      refine ⟨min θ θ₁, lt_min hθ hθ₁, fun z hz hza => ?_⟩
      rcases hu (h2 z hz (hza.trans_le (min_le_left _ _))) with h3 | h3
      · exact h3.trans_le (min_le_left _ _)
      · exact absurd ((mem_thickening_iff_infDist_lt hKn').2 (h3.trans_le (min_le_right _ _))) (disjoint_left.1 hdd (t6 ⟨z, ⟨hz, hza.trans_le (min_le_right _ _)⟩, rfl⟩))
    · obtain ⟨z, hz, hza⟩ := low_nonempty hθ₁
      have h3 := t6 ⟨z, ⟨hz, hza⟩, rfl⟩
      have h4 := t6 ⟨l * z, ⟨hdm hz, by rw [arg_real_mul _ hl0]; exact hza⟩, rfl⟩
      rw [h z hz] at h4
      refine disjoint_left.1 hdd h4 ?_
      obtain ⟨y, hy, hyd⟩ := mem_thickening_iff.1 h3
      exact mem_thickening_iff.2 ⟨-y, ⟨y, hy, rfl⟩, by rw [dist_neg_neg]; exact hyd⟩
  rcases hside with h | h
  · exact key S s1 s3 s7 s6 s5 h
  · refine key (fun z => -S z) s1.neg (fun z hz => by rw [fc_neg]; exact s3 z hz) (fun ε hε => ?_) (fun z hz => by rw [s6 z hz]) (s5.imp (fun h z hz => by rw [h z hz]) fun h z hz => by rw [h z hz]) ?_
    · obtain ⟨θ, hθ, h2⟩ := s7 ε hε
      refine ⟨θ, hθ, fun z hz hza => ?_⟩
      obtain ⟨y, hy, hyw⟩ := (infDist_lt_iff (by rw [H.preimage_fc i]; exact (H.nonempty i).mono subset_union_left)).1 (h2 z hz hza)
      refine (infDist_le_dist_of_mem (x := -S z) (y := -y) ?_).trans_lt (by rw [dist_neg_neg]; exact hyw)
      show fc c (-y) ∈ K (next i)
      rw [fc_neg]; exact hy
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, hyd⟩ := mem_thickening_iff.1 (h ⟨z, hz, rfl⟩)
      exact mem_thickening_iff.2 ⟨y, hy, by rw [← dist_neg_neg, neg_neg]; exact hyd⟩

variable {Pa : Fin k → ℂ → ℂ} {g : Fin k → ℝ}

/-- **The annular widths of a bush and its image.** -/
theorem gen_next (H : PrimCycle (Homeomorph.refl ℂ) c K next) (hYc : IsPreconnected (surface c K 1)) (hcov : ∀ i, IsDiscCov (Pa i) (ball 0 1) (surface c K 1)) (hl : ∀ i, RingEnd (Pa i ∘ uncayley) (surface c K 1) (K i) (g i)) (hgen : ∀ i, IsGen (Pa i ∘ uncayley) (g i)) (i : Fin k) :
    g i ≤ g (next i) ^ 2 ∧ (c ∉ K (next i) → g i ≤ g (next i)) := by
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := exists_root_cover H (hcov _) (hl (next i))
  have hY := isOpen_surface (c := c) H.compact 1
  exact ⟨gen_le (hcov i) hY hYc (hl i) (hgen i) s1 s2 (one_lt_pow₀ (hl _).one_lt two_ne_zero) s4 s3, fun hc => gen_le (hcov i) hY hYc (hl i) (hgen i) s1 s2 (hl _).one_lt (s5 hc) s3⟩

/-- **The annular widths of all bushes are comparable.** -/
theorem gen_all (H : PrimCycle (Homeomorph.refl ℂ) c K next) (horb : ∀ i j, ∃ n, next^[n] i = j) (hYc : IsPreconnected (surface c K 1)) (hcov : ∀ i, IsDiscCov (Pa i) (ball 0 1) (surface c K 1)) (hl : ∀ i, RingEnd (Pa i ∘ uncayley) (surface c K 1) (K i) (g i)) (hgen : ∀ i, IsGen (Pa i ∘ uncayley) (g i)) (i j : Fin k) :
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
  set n := Nat.find (horb i j) with hn
  have hnj : next^[n] i = j := Nat.find_spec (horb i j)
  by_cases hhit : ∃ m, 1 ≤ m ∧ m ≤ n ∧ c ∈ K (next^[m] i)
  · obtain ⟨m, hm1, hmn, hm⟩ := hhit
    -- the critical value is met only once
    have huniq : ∀ m', 1 ≤ m' → m' ≤ n → c ∈ K (next^[m'] i) → m' = m := by
      have key : ∀ a b, a < b → b ≤ n → next^[a] i ≠ next^[b] i := fun a b hab hbn e => by
        have h2 : next^[n - b + a] i = j := by rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply, Nat.sub_add_cancel hbn, hnj]
        exact absurd (Nat.find_min' (horb i j) h2) (not_le.2 (by omega))
      intro m' h1' h2' h3'
      have e : next^[m'] i = next^[m] i := by
        by_contra h; exact disjoint_left.1 (H.disj _ _ h) h3' hm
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
