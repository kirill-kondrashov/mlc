import MlcUnconditional.RayCore
import TauCeti.MeasureTheory.Measure.Lebesgue.Isodiametric

/-!
# Diameter estimates from the areas of nested compact sets

The series test in Section 14 of the preprint. The two areas in the potential cancel after
two steps and the diameter term controls thin sets. The rate hypothesis
in the last theorem is a separate geometric problem.
-/

open Set Filter Topology MeasureTheory Metric

namespace MLC.Necklace

open MLC.Quadratic

noncomputable section

def areaProduct (κ : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∏ n ∈ Finset.range N, (1 + κ n / Real.pi)

variable {X : ℕ → Set ℂ} {κ : ℕ → ℝ}

private lemma area_le_quarter {S : Set ℂ} (h : IsCompact S) :
    volume.real S ≤ Real.pi / 4 * diam S ^ 2 := by
  have hm := Measure.addHaar_le_addHaar_closedBall_diam_div_two volume h.isBounded 0
  rw [Complex.volume_closedBall] at hm
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top) hm
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal
    (div_nonneg diam_nonneg (by norm_num : (0 : ℝ) ≤ 2))] at hr
  calc volume.real S ≤ (diam S / 2) ^ 2 * Real.pi := hr
       _ = _ := by ring

/-- A finite estimate, valid even when many of the weights vanish. -/
theorem diam_sq_mul_areaProduct_le (hX : Antitone X) (hc : ∀ n, IsCompact (X n))
    (hk : ∀ n, 0 ≤ κ n)
    (ha : ∀ n, κ n * diam (X (n + 1)) ^ 2 ≤ volume.real (X n \ X (n + 2))) (N : ℕ) :
    diam (X N) ^ 2 * areaProduct κ N ≤ 2 * diam (X 0) ^ 2 := by
  let F := fun n => Real.pi / 2 * diam (X n) ^ 2 + volume.real (X n) + volume.real (X (n+1))
  have hd : ∀ n, diam (X (n + 1)) ^ 2 ≤ diam (X n) ^ 2 := fun n =>
    pow_le_pow_left₀ diam_nonneg (diam_mono (hX (Nat.le_succ n)) (hc n).isBounded) 2
  have hu : ∀ n, F n ≤ Real.pi * diam (X n) ^ 2 := by
    intro n
    unfold F
    linarith [area_le_quarter (hc n), area_le_quarter (hc (n+1)),
      mul_le_mul_of_nonneg_left (hd n) Real.pi_pos.le]
  have step : ∀ n, F (n + 1) * (1 + κ n / Real.pi) ≤ F n := by
    intro n
    have hl := ha n
    rw [measureReal_sdiff (hX (by omega : n ≤ n + 2)) (hc _).measurableSet
      (hc n).measure_lt_top.ne] at hl
    have h1 : F (n+1) * (κ n / Real.pi) ≤ κ n * diam (X (n+1)) ^ 2 := by
      refine (mul_le_mul_of_nonneg_right (hu (n+1)) (div_nonneg (hk n) Real.pi_pos.le)).trans ?_
      apply le_of_eq
      field_simp
    rw [mul_add, mul_one]
    refine (add_le_add_right (h1.trans hl) _).trans ?_
    unfold F
    linarith [mul_le_mul_of_nonneg_left (hd n) Real.pi_pos.le]
  have hp : ∀ n, 0 ≤ areaProduct κ n := fun _ =>
    Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (div_nonneg (hk i) Real.pi_pos.le)
  have bound : F N * areaProduct κ N ≤ F 0 := by
    induction N with
    | zero => simp [areaProduct]
    | succ n ih =>
      rw [show areaProduct κ (n+1) = areaProduct κ n * (1 + κ n / Real.pi) from
        Finset.prod_range_succ _ _, mul_comm (areaProduct κ n), ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (step n) (hp n)).trans ih
  have low : Real.pi / 2 * diam (X N) ^ 2 ≤ F N :=
    (le_add_of_nonneg_right measureReal_nonneg).trans (le_add_of_nonneg_right measureReal_nonneg)
  have h := (mul_le_mul_of_nonneg_right low (hp N)).trans (bound.trans (hu 0))
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith

lemma areaProduct_pos (hk : ∀ n, 0 ≤ κ n) (n : ℕ) : 0 < areaProduct κ n :=
  Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hk i) Real.pi_pos.le)

/-- Compare the diameters with the reciprocal square roots of the products. -/
theorem summable_diam_of_areaProduct (hX : Antitone X) (hc : ∀ n, IsCompact (X n))
    (hk : ∀ n, 0 ≤ κ n)
    (ha : ∀ n, κ n * diam (X (n + 1)) ^ 2 ≤ volume.real (X n \ X (n + 2)))
    (hs : Summable fun n => 1 / Real.sqrt (areaProduct κ n)) :
    Summable fun n => diam (X n) := by
  refine Summable.of_nonneg_of_le (fun _ => diam_nonneg) ?_
    (hs.mul_left (Real.sqrt (2 * diam (X 0) ^ 2)))
  intro n
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (Real.sqrt_pos.2 (areaProduct_pos hk n))]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt (areaProduct_pos hk n).le]
  exact diam_sq_mul_areaProduct_le hX hc hk ha n

/-- A checkable sufficient growth condition on the partial products. -/
theorem summable_inv_sqrt_areaProduct_of_power {a : ℝ} (ha : 0 < a)
    (hp : ∀ n : ℕ, a * ((n : ℝ) + 1) ^ 4 ≤ areaProduct κ n) :
    Summable fun n => 1 / Real.sqrt (areaProduct κ n) := by
  have hs := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by decide : 1 < 2))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ (hs.mul_left (1 / Real.sqrt a))
  intro n
  simp only [Nat.cast_add, Nat.cast_one, div_mul_div_comm, one_mul]
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt ha.le, ← pow_mul]
  exact hp n

/-- Convergence of the series already suffices without any area hypothesis. -/
theorem locallyConnectedAt_of_summable_diam {c : ℂ} (hc : c ∈ MandelbrotSet)
    {q : ℕ → ℕ} (C : ∀ n, RayCopy c (q n))
    (hs : Summable fun n => diam (C n).carrier) :
    Research.LocallyConnectedAtSet MandelbrotSet ⟨c,hc⟩ := by
  refine locallyConnectedAt_of_small hc fun ε hε => ?_
  obtain ⟨n, hn⟩ := (hs.tendsto_atTop_zero.eventually (gt_mem_nhds hε)).exists
  exact ⟨_, C n, hn⟩

theorem locallyConnectedAt_of_areaProduct {c : ℂ} (hc : c ∈ MandelbrotSet)
    {q : ℕ → ℕ} (C : ∀ n, RayCopy c (q n)) (hC : Antitone fun n => (C n).carrier)
    (hk : ∀ n, 0 ≤ κ n)
    (ha : ∀ n, κ n * diam (C (n+1)).carrier ^ 2 ≤
      volume.real ((C n).carrier \ (C (n+2)).carrier))
    {a : ℝ} (hpos : 0 < a) (hp : ∀ n : ℕ, a * ((n : ℝ) + 1) ^ 4 ≤ areaProduct κ n) :
    Research.LocallyConnectedAtSet MandelbrotSet ⟨c,hc⟩ :=
  locallyConnectedAt_of_summable_diam hc C (summable_diam_of_areaProduct hC
    (fun n => (C n).isCompact) hk ha (summable_inv_sqrt_areaProduct_of_power hpos hp))

/-- A series on a selection of copies at each core parameter. No comparison
of consecutive periods and no single hyperbolic component are required. -/
def SummableCopies : Prop :=
  ∀ c ∈ MandelbrotSet, RayCore c → ∃ (q : ℕ → ℕ) (C : ∀ n, RayCopy c (q n)),
    Summable fun n => diam (C n).carrier

theorem locallyConnectedSpace_iff_summableCopies :
    LocallyConnectedSpace MandelbrotSet ↔ SummableCopies := by
  constructor
  · intro h c hc hcore
    have hs : ∀ n : ℕ, ∃ q, ∃ C : RayCopy c q, diam C.carrier < (1 / 2 : ℝ)^n := by
      intro n
      obtain ⟨Q,hQ⟩ := rayNecklace_of_locallyConnectedSpace h c hc hcore.1
        ((1 / 2 : ℝ)^n) (by positivity)
      obtain ⟨q,hq,hp⟩ := hcore.1 Q
      obtain ⟨C⟩ := exists_rayCopy hc hp
      exact ⟨q,C,hQ q hq.le C⟩
    choose q C hC using hs
    exact ⟨q,C,Summable.of_nonneg_of_le (fun _ => diam_nonneg) (fun n => (hC n).le)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))⟩
  · intro h
    rw [Research.locallyConnectedSpace_iff_pointwise]
    rintro ⟨c,hc⟩
    by_cases hcore : RayCore c
    · obtain ⟨q,C,hs⟩ := h c hc hcore
      exact locallyConnectedAt_of_summable_diam hc C hs
    · exact locallyConnectedAt_of_not_core hc hcore

end
end MLC.Necklace
