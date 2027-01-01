import MlcUnconditional.HalfPlaneCover

/-!
# The end of an annular cover at a hole

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

Let `p : S → Y` be the annular cover of a plane domain, `S` a strip `{0 < im < h}` or the half plane, `p (w + 1) = p w`, and let `f` be a lift of a ring `P : {0 < im < a} → Y` that tends to a compact set `K` off `Y` as `im → 0`.

* `end_or`: `im (f w)` tends to one of the two ends of `S`, uniformly, as `im w → 0`.
* **`tends_to_hole`**: if this is the end `0`, then `p` itself tends to `K` as `im → 0`: all of `S` near this end is covered by the ring.
-/

open Set Filter Topology Metric

namespace MLC.Waves

noncomputable section

/-- The strip, or the half plane for `h = ⊤`. -/
def band (h : EReal) : Set ℂ := {w | 0 < w.im ∧ (w.im : EReal) < h}

lemma strip_eq_band (h : ℝ) : strip h = band h := by ext w; simp [strip, band]
lemma upper_eq_band : upper = band ⊤ := by ext w; simp [upper, band, EReal.coe_lt_top]

variable {h : EReal} {a : ℝ} {p f P : ℂ → ℂ} {K Y : Set ℂ}

/-- The part of a band between two heights, modulo translations, is compact. -/
lemma isCompact_box (δ H : ℝ) : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc δ H) := isCompact_Icc.reProdIm isCompact_Icc

lemma add_int_of_add_one {S : Set ℂ} {q : ℂ → ℂ} {c : ℂ} (hS : ∀ w, w + 1 ∈ S ↔ w ∈ S) (hq : ∀ w ∈ S, q (w + 1) = q w + c) (w : ℂ) (hw : w ∈ S) (n : ℤ) : q (w + n) = q w + n * c ∧ w + n ∈ S := by
  induction n using Int.induction_on with
  | zero => simpa using hw
  | succ n ih =>
    have e : w + ((n + 1 : ℤ) : ℂ) = w + (n : ℤ) + 1 := by push_cast; ring
    rw [e]
    exact ⟨by rw [hq _ ih.2, ih.1]; push_cast; ring, (hS _).2 ih.2⟩
  | pred n ih =>
    have e : w + (-(n : ℤ) : ℤ) = w + ((-(n : ℤ) - 1 : ℤ) : ℂ) + 1 := by push_cast; ring
    have h1 : w + ((-(n : ℤ) - 1 : ℤ) : ℂ) ∈ S := (hS _).1 (e ▸ ih.2)
    have h2 := hq _ h1
    rw [← e, ih.1] at h2
    refine ⟨?_, h1⟩
    have : q (w + ((-(n : ℤ) - 1 : ℤ) : ℂ)) = q w + (-(n : ℤ) : ℤ) * c - c := by rw [h2]; ring
    rw [this]; push_cast; ring

lemma band_add {w : ℂ} : w + 1 ∈ band h ↔ w ∈ band h := by simp [band]

/-- The data of a ring that comes to a hole, in an annular cover. -/
structure HoleData (h : EReal) (a : ℝ) (p f P : ℂ → ℂ) (K Y : Set ℂ) : Prop where
  pos : 0 < a
  cont : ContinuousOn p (band h)
  maps : MapsTo p (band h) Y
  period : ∀ w ∈ band h, p (w + 1) = p w
  holo : DifferentiableOn ℂ f (strip a)
  inj : InjOn f (strip a)
  into : MapsTo f (strip a) (band h)
  shift : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ w ∈ strip a, f (w + 1) = f w + c
  lift : ∀ w ∈ strip a, p (f w) = P w
  compact : IsCompact K
  nonempty : K.Nonempty
  off : Disjoint K Y
  tends : ∀ ε > 0, ∃ η > 0, ∀ w ∈ strip a, w.im < η → infDist (P w) K < ε

/-- **Near the hole the lift leaves every inner part of the band.** -/
lemma HoleData.leaves (D : HoleData h a p f P K Y) {δ H : ℝ} (hδ : 0 < δ) (hH : (H : EReal) < h) : ∃ η > 0, ∀ w ∈ strip a, w.im < η → (f w).im < δ ∨ H < (f w).im := by
  set B := Icc (0 : ℝ) 1 ×ℂ Icc δ H with hB
  have hBs : B ⊆ band h := fun w hw => ⟨hδ.trans_le hw.2.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hw.2.2) hH⟩
  have hc : IsCompact (p '' B) := (isCompact_box δ H).image_of_continuousOn (D.cont.mono hBs)
  obtain ⟨ε, hε, hεd⟩ : ∃ ε > 0, ∀ y ∈ p '' B, ε ≤ infDist y K := by
    rcases (p '' B).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨y, hy, hmin⟩ := hc.exists_isMinOn hne (continuous_infDist_pt K).continuousOn
    refine ⟨infDist y K, (D.compact.isClosed.notMem_iff_infDist_pos D.nonempty).1 fun h => ?_, fun z hz => hmin hz⟩
    obtain ⟨w, hw, rfl⟩ := hy
    exact disjoint_left.1 D.off h (D.maps (hBs hw))
  obtain ⟨η, hη, hηP⟩ := D.tends ε hε
  refine ⟨η, hη, fun w hw hwη => ?_⟩
  by_contra hno
  push Not at hno
  have h1 := D.into hw
  have h2 := add_int_of_add_one (S := band h) (q := p) (c := 0) (fun w => band_add) (fun w hw => by rw [D.period w hw, add_zero]) (f w) h1 (-⌊(f w).re⌋)
  have h3 : f w + ((-⌊(f w).re⌋ : ℤ) : ℂ) ∈ B := by
    refine ⟨?_, ?_⟩
    · have h4 := Int.floor_le (f w).re
      have h5 := Int.lt_floor_add_one (f w).re
      simp only [mem_preimage, Complex.add_re, Int.cast_neg, Complex.neg_re, Complex.intCast_re]
      constructor <;> linarith
    · simp only [mem_preimage, Complex.add_im, Complex.intCast_im, add_zero]
      exact hno
  have h4 := hεd _ (mem_image_of_mem p h3)
  rw [h2.1, mul_zero, add_zero, D.lift w hw] at h4
  exact absurd (hηP w hw hwη) (not_lt.2 h4)

/-- **One of the two ends.** -/
theorem HoleData.end_or (D : HoleData h a p f P K Y) (h0 : 0 < h) : (∀ δ > 0, ∃ η > 0, ∀ w ∈ strip a, w.im < η → (f w).im < δ) ∨ ∀ H : ℝ, (H : EReal) < h → ∃ η > 0, ∀ w ∈ strip a, w.im < η → H < (f w).im := by
  obtain ⟨m, hm0, hmh⟩ := EReal.lt_iff_exists_real_btwn.1 h0
  have hm0' : 0 < m := by exact_mod_cast hm0
  -- the lower part of the strip is connected
  have hconn : ∀ η > 0, IsPreconnected (f '' (strip a ∩ {w | w.im < η})) := fun η _ => by
    refine IsPreconnected.image ?_ f (D.holo.continuousOn.mono inter_subset_left)
    have e : strip a ∩ {w : ℂ | w.im < η} = Complex.im ⁻¹' Ioo 0 (min a η) := by
      ext w; simp only [strip, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioo, lt_min_iff, and_assoc]
    rw [e]
    exact ((convex_Ioo 0 (min a η)).is_linear_preimage Complex.imLm.isLinear).isPreconnected
  have side : ∀ {δ H η : ℝ}, 0 < η → δ ≤ H → (∀ w ∈ strip a, w.im < η → (f w).im < δ ∨ H < (f w).im) → (∀ w ∈ strip a, w.im < η → (f w).im < δ) ∨ ∀ w ∈ strip a, w.im < η → H < (f w).im := by
    intro δ H η hη hδH hsp
    by_contra hno
    push Not at hno
    obtain ⟨⟨w, hw, hw1, hw2⟩, v, hv, hv1, hv2⟩ := hno
    have h1 : H < (f w).im := (hsp w hw hw1).resolve_left (not_lt.2 hw2)
    have h2 : (f v).im < δ := (hsp v hv hv1).resolve_right (not_lt.2 hv2)
    obtain ⟨y, hy, hy'⟩ := (hconn η hη).image Complex.im Complex.continuous_im.continuousOn |>.ordConnected.out (mem_image_of_mem _ (mem_image_of_mem f ⟨hv, hv1⟩)) (mem_image_of_mem _ (mem_image_of_mem f ⟨hw, hw1⟩)) ⟨h2.le, hδH.trans h1.le⟩
    obtain ⟨u, ⟨hu, hu1⟩, rfl⟩ := hy
    rcases hsp u hu hu1 with h3 | h3
    · exact absurd hy' h3.ne
    · exact absurd hy' (lt_of_le_of_lt hδH h3).ne'
  obtain ⟨η₀, hη₀, hsp₀⟩ := D.leaves hm0' hmh
  rcases side hη₀ le_rfl hsp₀ with hlow | hhigh
  · left
    intro δ hδ
    obtain ⟨η, hη, hsp⟩ := D.leaves (δ := min δ m) (lt_min hδ hm0') hmh
    refine ⟨min η η₀, lt_min hη hη₀, fun w hw hwη => ?_⟩
    have h1 := hlow w hw (hwη.trans_le (min_le_right _ _))
    exact ((hsp w hw (hwη.trans_le (min_le_left _ _))).resolve_right (not_lt.2 h1.le)).trans_le (min_le_left _ _)
  · right
    intro H hH
    have hH' : ((max H m : ℝ) : EReal) < h := by rcases max_choice H m with e | e <;> rw [e] <;> assumption
    obtain ⟨η, hη, hsp⟩ := D.leaves hm0' hH'
    refine ⟨min η η₀, lt_min hη hη₀, fun w hw hwη => ?_⟩
    have h1 := hhigh w hw (hwη.trans_le (min_le_right _ _))
    exact lt_of_le_of_lt (le_max_left _ _) ((hsp w hw (hwη.trans_le (min_le_left _ _))).resolve_left (not_lt.2 h1.le))

/-- **The end of the band is covered by the ring.** -/
theorem HoleData.covered (D : HoleData h a p f P K Y) (hlow : ∀ δ > 0, ∃ η > 0, ∀ w ∈ strip a, w.im < η → (f w).im < δ) {η₁ : ℝ} (hη₁ : 0 < η₁) : ∃ δ > 0, ∀ w ∈ band h, w.im < δ → ∃ w' ∈ strip a, w'.im < η₁ ∧ f w' = w := by
  have ha := D.pos
  -- a line in the ring
  set c := min (η₁ / 2) (a / 2) with hc
  have hc0 : 0 < c := lt_min (by linarith) (by linarith)
  have hca : c < a := (min_le_right _ _).trans_lt (by linarith)
  have hcη : c < η₁ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨k, hk, hshift⟩ := D.shift
  have hsa : ∀ w : ℂ, w + 1 ∈ strip a ↔ w ∈ strip a := fun w => by simp [strip]
  have hint := fun (w : ℂ) (hw : w ∈ strip a) (n : ℤ) => add_int_of_add_one hsa hshift w hw n
  have him : ∀ (w : ℂ) (n : ℤ), w ∈ strip a → (f (w + n)).im = (f w).im := fun w n hw => by
    rw [(hint w hw n).1]; simp
  -- its image has a positive height
  set ℓ := Icc (0 : ℝ) 1 ×ℂ Icc c c with hℓ
  have hℓs : ℓ ⊆ strip a := fun w hw => ⟨hc0.trans_le hw.2.1, lt_of_le_of_lt hw.2.2 hca⟩
  have hℓne : ℓ.Nonempty := ⟨⟨0, c⟩, by simp [hℓ, Complex.mem_reProdIm]⟩
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_box c c).exists_isMinOn hℓne (Complex.continuous_im.comp_continuousOn (D.holo.continuousOn.mono hℓs))
  set m := (f w₀).im with hm
  have hm0 : 0 < m := (D.into (hℓs hw₀)).1
  have hfract : ∀ w : ℂ, (w + ((-⌊w.re⌋ : ℤ) : ℂ)).re ∈ Icc (0 : ℝ) 1 := fun w => by
    have h4 := Int.floor_le w.re
    have h5 := Int.lt_floor_add_one w.re
    simp only [Complex.add_re, Int.cast_neg, Complex.neg_re, Complex.intCast_re]
    constructor <;> linarith
  have hline : ∀ w : ℂ, w.im = c → m ≤ (f w).im := fun w hw => by
    have hws : w ∈ strip a := ⟨by rw [hw]; exact hc0, by rw [hw]; exact hca⟩
    rw [← him w (-⌊w.re⌋) hws]
    exact hmin (show _ ∈ ℓ from ⟨hfract w, by simp [hw]⟩)
  -- the region below that height is covered
  set A := f '' (strip a ∩ {w | w.im < c}) with hA
  have hAo : IsOpen A := TauCeti.isOpen_image_of_differentiableOn_of_injOn ((isOpen_strip a).inter (isOpen_lt Complex.continuous_im continuous_const)) (D.holo.mono inter_subset_left) (D.inj.mono inter_subset_left)
  set B : Set ℂ := Complex.im ⁻¹' Ioo 0 m with hB
  have hBc : IsPreconnected B := ((convex_Ioo 0 m).is_linear_preimage Complex.imLm.isLinear).isPreconnected
  set e : ℂ → ℂ := fun v => Complex.exp (2 * Real.pi * Complex.I * v) with he
  have hec : Continuous e := by fun_prop
  have hcov : B ⊆ A := by
    refine hBc.subset_of_closure_inter_subset hAo ?_ ?_
    · obtain ⟨η, hη, h1⟩ := hlow m hm0
      set y := min (η / 2) (c / 2) with hy
      have hy0 : 0 < y := lt_min (by linarith) (by linarith)
      have hyc : y < c := (min_le_right _ _).trans_lt (by linarith)
      have hyη : y < η := (min_le_left _ _).trans_lt (by linarith)
      have hw : (⟨0, y⟩ : ℂ) ∈ strip a := ⟨hy0, hyc.trans hca⟩
      exact ⟨f ⟨0, y⟩, ⟨(D.into hw).1, h1 _ hw hyη⟩, mem_image_of_mem f ⟨hw, hyc⟩⟩
    · rintro b ⟨hbA, hbB⟩
      have hb0 : 0 < b.im := hbB.1
      obtain ⟨η, hη, h1⟩ := hlow (b.im / 2) (half_pos hb0)
      -- the points of `A` near `b` are, modulo translations, in the image of a compact box
      set box := Icc (0 : ℝ) 1 ×ℂ Icc η c with hbox
      have hbs : box ⊆ strip a := fun w hw => ⟨hη.trans_le hw.2.1, lt_of_le_of_lt hw.2.2 hca⟩
      have hE : IsClosed (e ⁻¹' (e '' (f '' box))) := (((isCompact_box η c).image_of_continuousOn (D.holo.continuousOn.mono hbs)).image hec).isClosed.preimage hec
      have hsub : A ∩ {v | b.im / 2 < v.im} ⊆ e ⁻¹' (e '' (f '' box)) := by
        rintro _ ⟨⟨w, ⟨hw, hwc⟩, rfl⟩, hv⟩
        have hwη : η ≤ w.im := by
          by_contra h2
          exact absurd (h1 w hw (not_le.1 h2)) (not_lt.2 (le_of_lt hv))
        refine ⟨f (w + ((-⌊w.re⌋ : ℤ) : ℂ)), mem_image_of_mem f ⟨hfract w, ?_⟩, ?_⟩
        · simp only [mem_preimage, Complex.add_im, Complex.intCast_im, add_zero]; exact ⟨hwη, le_of_lt hwc⟩
        · rw [(hint w hw _).1]
          simp only [he]
          rw [Complex.exp_eq_exp_iff_exists_int]
          exact ⟨-⌊w.re⌋ * k, by push_cast; ring⟩
      have hbE : b ∈ e ⁻¹' (e '' (f '' box)) := by
        refine hE.closure_subset_iff.2 hsub ?_
        rw [inter_comm]
        exact (isOpen_lt continuous_const Complex.continuous_im).inter_closure ⟨show b.im / 2 < b.im by linarith, hbA⟩
      obtain ⟨_, ⟨w, hw, rfl⟩, hwb⟩ := hbE
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hwb
      have hbw : b = f w - n := by
        have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
        have h3 : (2 * Real.pi * Complex.I : ℂ) * (f w) = 2 * Real.pi * Complex.I * (b + n) := by rw [hn]; ring
        rw [mul_left_cancel₀ h2 h3]; ring
      have hws := hbs hw
      have hwc : w.im < c := by
        refine lt_of_le_of_ne hw.2.2 fun h2 => ?_
        have h3 := hline w h2
        have h4 : b.im = (f w).im := by rw [hbw]; simp
        exact absurd hbB.2 (not_lt.2 (h4 ▸ h3))
      refine ⟨w + ((-(n * k) : ℤ) : ℂ), ⟨(hint w hws _).2, by simpa using hwc⟩, ?_⟩
      rw [(hint w hws _).1, hbw]
      have hkk : (k : ℂ) * k = 1 := by rcases hk with h | h <;> rw [h] <;> norm_num
      push_cast
      linear_combination (-(n : ℂ)) * hkk
  refine ⟨m, hm0, fun w hw hwm => ?_⟩
  obtain ⟨w', ⟨hw', hwc⟩, rfl⟩ := hcov (show w ∈ B from ⟨hw.1, hwm⟩)
  exact ⟨w', hw', lt_trans hwc hcη, rfl⟩

/-- **The cover tends to the hole at this end.** -/
theorem HoleData.tends_to_hole (D : HoleData h a p f P K Y) (hlow : ∀ δ > 0, ∃ η > 0, ∀ w ∈ strip a, w.im < η → (f w).im < δ) : ∀ ε > 0, ∃ δ > 0, ∀ w ∈ band h, w.im < δ → infDist (p w) K < ε := by
  intro ε hε
  obtain ⟨η₁, hη₁, hP⟩ := D.tends ε hε
  obtain ⟨δ, hδ, h1⟩ := D.covered hlow hη₁
  refine ⟨δ, hδ, fun w hw hwδ => ?_⟩
  obtain ⟨w', hw', hη, rfl⟩ := h1 w hw hwδ
  rw [D.lift w' hw']
  exact hP w' hw' hη

/-- **Every point of the domain near the hole is the image of a low point**, if the ring fills a neighbourhood of the hole. -/
theorem HoleData.near (D : HoleData h a p f P K Y) (hlow : ∀ δ > 0, ∃ η > 0, ∀ w ∈ strip a, w.im < η → (f w).im < δ) (hcov : ∀ η > 0, ∃ ε > 0, ∀ y ∈ Y, infDist y K < ε → ∃ w ∈ strip a, w.im < η ∧ P w = y) :
    ∀ δ > 0, ∃ ε > 0, ∀ y ∈ Y, infDist y K < ε → ∃ w ∈ band h, w.im < δ ∧ p w = y := by
  intro δ hδ
  obtain ⟨η, hη, h1⟩ := hlow δ hδ
  obtain ⟨ε, hε, h2⟩ := hcov η hη
  refine ⟨ε, hε, fun y hy hyK => ?_⟩
  obtain ⟨w, hw, hwη, rfl⟩ := h2 y hy hyK
  exact ⟨f w, D.into hw, h1 w hw hwη, D.lift w hw⟩

/-- **Low points with the same image have the same height.** -/
theorem HoleData.sep (D : HoleData h a p f P K Y) (hlow : ∀ δ > 0, ∃ η > 0, ∀ w ∈ strip a, w.im < η → (f w).im < δ) (hPi : ∀ w ∈ strip a, ∀ v ∈ strip a, P w = P v → ∃ n : ℤ, v = w + n) :
    ∃ δ > 0, ∀ w ∈ band h, ∀ v ∈ band h, w.im < δ → v.im < δ → p w = p v → w.im = v.im := by
  obtain ⟨δ, hδ, h1⟩ := D.covered hlow one_pos
  obtain ⟨k, -, hk⟩ := D.shift
  refine ⟨δ, hδ, fun w hw v hv hwδ hvδ e => ?_⟩
  obtain ⟨w', hw', -, rfl⟩ := h1 w hw hwδ
  obtain ⟨v', hv', -, rfl⟩ := h1 v hv hvδ
  rw [D.lift w' hw', D.lift v' hv'] at e
  obtain ⟨n, rfl⟩ := hPi w' hw' v' hv' e
  rw [(add_int_of_add_one (S := strip a) (fun w => by simp [strip]) hk w' hw' n).1]
  simp

end

end MLC.Waves
