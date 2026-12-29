import MlcUnconditional.AnnularBound

/-!
# The width of the annular covering

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Width of the annular cover". No code of Kurik, no result of Jaswal.

* `exists_generator`: the dilations under which the annular covering is invariant are the powers of one of them.
* `leaving`: the arcs from a bush to the other bushes and to the outer piece.
* **`annular_width_le`**: `log l ≤ 96 π W + 128 π² k²`, where `W` is the width of the arcs that leave the bush `K i`, and `K i` is a bush whose loops around the others are not small.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles

noncomputable section

/-- `l` generates the dilations under which `R` is invariant. -/
def IsGen (R : ℂ → ℂ) (l : ℝ) : Prop := ∀ c : ℝ, 0 < c → (∀ y ∈ upper, R (c * y) = R y) → ∃ n : ℤ, c = l ^ n

lemma dil_mem {c : ℝ} (hc : 0 < c) {y : ℂ} (hy : y ∈ upper) : (c : ℂ) * y ∈ upper := by
  have hy' : 0 < y.im := hy
  show 0 < ((c : ℂ) * y).im
  rw [im_ofReal_mul]; positivity

/-- **The dilations are the powers of one of them.** -/
theorem exists_generator {P₁ : ℂ → ℂ} {Y K : Set ℂ} {l : ℝ} (hP : IsDiscCov P₁ (ball 0 1) Y) (hl : RingEnd (P₁ ∘ uncayley) Y K l) : ∃ l₀, RingEnd (P₁ ∘ uncayley) Y K l₀ ∧ IsGen (P₁ ∘ uncayley) l₀ := by
  set R := P₁ ∘ uncayley with hR
  -- the group of the logarithms
  let Γ : AddSubgroup ℝ :=
    { carrier := {t | ∀ y ∈ upper, R ((Real.exp t : ℝ) * y) = R y}
      zero_mem' := fun y _ => by simp
      add_mem' := fun {a b} ha hb y hy => by
        have h1 := ha _ (dil_mem (Real.exp_pos b) hy)
        rw [Real.exp_add, ofReal_mul, mul_assoc, h1]; exact hb y hy
      neg_mem' := fun {a} ha y hy => by
        have h1 := ha _ (dil_mem (Real.exp_pos (-a)) hy)
        rw [← mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one, one_mul] at h1
        exact h1.symm }
  have hΓ : ∀ t, t ∈ Γ ↔ ∀ y ∈ upper, R ((Real.exp t : ℝ) * y) = R y := fun t => Iff.rfl
  have hI : I ∈ upper := by show 0 < I.im; simp
  have hlog : Real.log l ∈ Γ := (hΓ _).2 fun y hy => by rw [Real.exp_log (one_pos.trans hl.one_lt)]; exact hl.dil y hy
  have hlog0 := Real.log_pos hl.one_lt
  have hcyc : ∃ a : ℝ, Γ = AddSubgroup.zmultiples a := by
    rcases Γ.dense_or_isCyclic with h | h
    · exfalso
      -- the covering is injective near `I`
      have h1 : ∀ᶠ z in 𝓝[≠] I, R z ≠ R I := ((hP.halfPlane.1.differentiableAt (isOpen_upper.mem_nhds hI)).hasDerivAt).eventually_ne (hP.halfPlane.2.2.1 I hI)
      have h2 : Tendsto (fun t : ℝ => ((Real.exp t : ℝ) : ℂ) * I) (𝓝[≠] 0) (𝓝[≠] I) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h3 := (by fun_prop : Continuous fun t : ℝ => ((Real.exp t : ℝ) : ℂ) * I).tendsto 0
          simp only [Real.exp_zero, ofReal_one, one_mul] at h3
          exact h3.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht h4
          have h5 : ((Real.exp t : ℝ) : ℂ) = 1 := mul_right_cancel₀ I_ne_zero ((show _ = I from h4).trans (one_mul I).symm)
          exact ht (Real.exp_eq_one_iff _ |>.1 (by exact_mod_cast h5))
      have h3 := h2.eventually h1
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h3
      obtain ⟨ε, hε, h3⟩ := h3
      obtain ⟨t, ht, htΓ⟩ := h.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hε)
      refine h3 (y := t) ?_ (ne_of_gt ?_) ?_
      · rw [Real.dist_eq, sub_zero, abs_of_pos] <;> first | exact htΓ.2 | exact htΓ.1
      · exact htΓ.1
      · exact (hΓ t).1 ht I hI
    · obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq (H := Γ)).1 h
      exact ⟨a, ha.symm⟩
  obtain ⟨a, ha⟩ := hcyc
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [ha, AddSubgroup.mem_zmultiples_iff] at hlog
    obtain ⟨n, hn⟩ := hlog
    rw [smul_zero] at hn; linarith
  have habs : |a| ∈ Γ := by
    have h1 : a ∈ Γ := ha ▸ AddSubgroup.mem_zmultiples a
    rcases abs_choice a with h | h <;> rw [h]
    · exact h1
    · exact Γ.neg_mem h1
  refine ⟨Real.exp |a|, ⟨⟨Real.one_lt_exp_iff.2 (abs_pos.2 ha0), hl.lim, (hΓ _).1 habs⟩, hl.near, hl.sep⟩, fun c hc h => ?_⟩
  have h1 : Real.log c ∈ Γ := (hΓ _).2 fun y hy => by rw [Real.exp_log hc]; exact h y hy
  rw [ha, AddSubgroup.mem_zmultiples_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have h2 : ∃ m : ℤ, Real.log c = m * |a| := by
    rcases abs_choice a with h | h <;> rw [h]
    · exact ⟨n, by rw [← hn, zsmul_eq_mul]⟩
    · exact ⟨-n, by rw [← hn, zsmul_eq_mul]; push_cast; ring⟩
  obtain ⟨m, hm⟩ := h2
  exact ⟨m, by rw [← Real.rpow_intCast, ← Real.exp_mul, mul_comm, ← hm, Real.exp_log hc]⟩

/-- The arcs from the bush `K i` through `Y` to the other bushes and to the outer piece. -/
def leaving {k : ℕ} (Y E₀ : Set ℂ) (K : Fin k → Set ℂ) (i : Fin k) : Set (Set ℂ) := {T | ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ γ 0 ∈ K i ∧ MapsTo γ (Ioo 0 1) Y ∧ (γ 1 ∈ E₀ ∨ ∃ j ≠ i, γ 1 ∈ K j) ∧ T = γ '' Icc 0 1}

variable {k : ℕ} {Y E₀ : Set ℂ} {K : Fin k → Set ℂ} {z₀ : ℂ} {Pa : Fin k → ℂ → ℂ} {P : ℂ → ℂ} {i : Fin k} {l : ℝ}

/-- The area near a compact set. -/
lemma volume_near {C : Set ℂ} (hC : IsCompact C) (hCn : C.Nonempty) {r : ℝ} (hr : r ≤ diam C) (Y : Set ℂ) : volume {z | z ∈ Y ∧ infDist z C ≤ r} ≤ ENNReal.ofReal (4 * Real.pi * diam C ^ 2) := by
  obtain ⟨a, ha⟩ := hCn
  have hD := diam_nonneg (s := C)
  have h1 : {z | z ∈ Y ∧ infDist z C ≤ r} ⊆ closedBall a (2 * diam C) := fun z hz => by
    obtain ⟨y, hy, e⟩ := hC.exists_infDist_eq_dist ⟨a, ha⟩ z
    have h2 : dist z y ≤ r := e ▸ hz.2
    rw [mem_closedBall]
    linarith [dist_triangle z y a, dist_le_diam_of_mem hC.isBounded hy ha]
  refine (measure_mono h1).trans (le_of_eq ?_)
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [NNReal.coe_real_pi]; ring

/-- **Width of the annular covering.** -/
theorem annular_width_le (H : HoledDomain Y E₀ K z₀ Pa) (hE₀ : IsClosed E₀) (hP : Dom Y P) (hnt : (K i).Nontrivial)
    (hloop : ∀ (T : Set ℂ) (j : Fin k), IsCompact T → Disjoint (K j) (K i ∪ T) → Disjoint (K j) (Tiles.outer (K i ∪ T)) → diam (K i) ≤ k * diam T) (hl : RingEnd (Pa i ∘ uncayley) Y (K i) l) (hgen : IsGen (Pa i ∘ uncayley) l) :
    ENNReal.ofReal (Real.log l) ≤ ENNReal.ofReal (96 * Real.pi) * width (leaving Y E₀ K i) + ENNReal.ofReal (128 * Real.pi ^ 2 * k ^ 2) := by
  have hpi := Real.pi_pos
  have hk : (0 : ℝ) < k := by have := H.three; exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by have := H.three; exact_mod_cast (by omega : 1 ≤ k)
  have hD : 0 < diam (K i) := Metric.diam_pos hnt (H.compact i).isBounded
  have hYn : Yᶜ.Nonempty := by
    obtain ⟨y, hy⟩ := H.nonempty i
    exact ⟨y, fun h => disjoint_left.1 (H.off i) hy h⟩
  set lam := k / diam (K i) with hlam
  have hlam0 : 0 < lam := by positivity
  have hld : lam * diam (K i) = k := div_mul_cancel₀ _ hD.ne'
  by_cases hw : width (leaving Y E₀ K i) = ⊤
  · rw [hw, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne', top_add]; exact le_top
  have hc0 : ENNReal.ofReal (96 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  -- the estimate for one metric
  have hone : ∀ ε : ℝ≥0∞, ε ≠ 0 → ε ≠ ⊤ → ENNReal.ofReal (Real.log l) ≤ ENNReal.ofReal (96 * Real.pi) * (width (leaving Y E₀ K i) + ε) + ENNReal.ofReal (128 * Real.pi ^ 2 * k ^ 2) := fun ε hε hεt => by
    obtain ⟨ρ, hρ, h1, h2⟩ := exists_metric hw hε
    have hA : ∫⁻ y, ρ y ^ 2 ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hw, hεt⟩) h2
    have h3 := log_le_area H hE₀ hP hnt hloop hρ hA hlam0 (by rw [mul_assoc, hld]; linarith) (fun γ g1 g2 g3 g4 g5 => h1 _ ⟨γ, g1, g2, g3, g4, rfl⟩ g5) hl hgen
    refine h3.trans ?_
    have h4 : 1 / (4 * lam) ≤ diam (K i) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h5 : ∫⁻ z in {z | z ∈ Y ∧ infDist z (K i) ≤ 1 / (4 * lam)}, (avg ρ Y z + ENNReal.ofReal lam) ^ 2 ≤ 6 * (width (leaving Y E₀ K i) + ε) + ENNReal.ofReal (8 * Real.pi * k ^ 2) := by
      refine (lintegral_mono fun z => add_sq_le_two (avg ρ Y z) (ENNReal.ofReal lam)).trans ?_
      rw [lintegral_add_right _ measurable_const, setLIntegral_const, lintegral_const_mul' _ _ (by norm_num)]
      refine add_le_add ?_ ?_
      · calc 2 * ∫⁻ z in {z | z ∈ Y ∧ infDist z (K i) ≤ 1 / (4 * lam)}, avg ρ Y z ^ 2 ≤ 2 * (3 * ∫⁻ y, ρ y ^ 2) := by
              gcongr; exact (lintegral_mono_set (show {z | z ∈ Y ∧ infDist z (K i) ≤ 1 / (4 * lam)} ⊆ Y from fun z hz => hz.1)).trans (area_avg_le H.isOpen hYn hρ)
          _ ≤ 2 * (3 * (width (leaving Y E₀ K i) + ε)) := by gcongr; exact h2
          _ = _ := by ring
      · calc 2 * ENNReal.ofReal lam ^ 2 * volume {z | z ∈ Y ∧ infDist z (K i) ≤ 1 / (4 * lam)} ≤ 2 * ENNReal.ofReal lam ^ 2 * ENNReal.ofReal (4 * Real.pi * diam (K i) ^ 2) := by
              gcongr; exact volume_near (H.compact i) (H.nonempty i) h4 Y
          _ = ENNReal.ofReal (2 * lam ^ 2 * (4 * Real.pi * diam (K i) ^ 2)) := by
              rw [ENNReal.ofReal_mul (show 0 ≤ 2 * lam ^ 2 by positivity), ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow hlam0.le, ENNReal.ofReal_ofNat]
          _ = _ := by congr 1; rw [← hld]; ring
    calc ENNReal.ofReal (16 * Real.pi) * _ ≤ ENNReal.ofReal (16 * Real.pi) * (6 * (width (leaving Y E₀ K i) + ε) + ENNReal.ofReal (8 * Real.pi * k ^ 2)) := by gcongr
      _ = _ := by
        rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        · rw [← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        · ring
  -- the limit
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hct : ENNReal.ofReal (96 * Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 := hone (ε / ENNReal.ofReal (96 * Real.pi)) (ENNReal.div_pos (ENNReal.coe_ne_zero.2 hε.ne') hct).ne' (ENNReal.div_ne_top ENNReal.coe_ne_top hc0)
  rw [mul_add, ENNReal.mul_div_cancel hc0 hct] at h1
  refine h1.trans (le_of_eq (by ring))

/-- **There is a bush with a narrow annular covering.** -/
theorem exists_narrow (H : HoledDomain Y E₀ K z₀ Pa) (hE₀ : IsClosed E₀) (hP : Dom Y P) (hKc : ∀ i, IsPreconnected (K i)) (hnt : ∀ i, (K i).Nontrivial) :
    ∃ i : Fin k, ∀ l, RingEnd (Pa i ∘ uncayley) Y (K i) l → IsGen (Pa i ∘ uncayley) l → ENNReal.ofReal (Real.log l) ≤ ENNReal.ofReal (96 * Real.pi) * width (leaving Y E₀ K i) + ENNReal.ofReal (128 * Real.pi ^ 2 * k ^ 2) := by
  obtain ⟨i, hi⟩ := exists_large_loops (by have := H.three; omega) H.compact hKc H.nonempty
  exact ⟨i, fun l hl hg => annular_width_le H hE₀ hP (hnt i) hi hl hg⟩

end

end MLC.Waves
