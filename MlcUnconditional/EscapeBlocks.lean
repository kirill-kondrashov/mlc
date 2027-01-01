import MlcUnconditional.EscapeTriples
import MlcUnconditional.RayCore

/-!
# Disjoint blocks of escape times
-/

open Set Metric MeasureTheory
open scoped Real
namespace MLC.Necklace
open MLC.Quadratic
noncomputable section

def belowCap (n : ℕ) := {x : ℂ | 0 < greenM x ∧ greenM x < height n}

lemma cap_finite (n : ℕ) : volume (belowCap n) ≠ ⊤ :=
  measure_ne_top_of_subset (fun _ hx => hx.2.le)
    (isCompact_sublevel_greenM (height n)).measure_lt_top.ne

lemma cap_anti : Antitone belowCap := fun _ _ h _ hx =>
  ⟨hx.1,hx.2.trans_le (height_anti h)⟩

def capArea (n : ℕ) := volume.real (belowCap n)

def budget (k : ℕ) := capArea k + capArea (k+1) + capArea (k+2)

lemma energy_le_budget_drop (k : ℕ) :
    energy (k+1) ≤ budget k - budget (k+1) := by
  have he : extBand (height (k+1)) ⊆ belowCap k \ belowCap (k+3) := by
    rintro x ⟨hx,hx'⟩
    rw [height_succ] at hx hx'
    have hp := height_pos k
    refine ⟨⟨by linarith, by linarith⟩,fun h => ?_⟩
    have hh := h.2
    rw [height_succ,height_succ,height_succ] at hh
    linarith
  have hb := measureReal_mono (μ := volume) he
    (measure_ne_top_of_subset sdiff_subset (cap_finite k))
  have hm : MeasurableSet (belowCap (k+3)) :=
    (isOpen_Ioo.preimage continuous_greenM).measurableSet
  rw [measureReal_sdiff (cap_anti (by omega : k ≤ k+3)) hm (cap_finite k)] at hb
  refine hb.trans_eq ?_
  unfold budget capArea
  ring

lemma energy_sum_le (s : Finset ℕ) (hs : ∀ i ∈ s, 1 ≤ i) :
    ∑ i ∈ s, energy i ≤ 3 * capArea 0 := by
  obtain ⟨n,hn⟩ := s.exists_nat_subset_range
  have hi : s ⊆ Finset.Ico 1 (n+1) := by
    intro i h
    exact Finset.mem_Ico.mpr ⟨hs i h,(Finset.mem_range.mp (hn h)).trans (Nat.lt_succ_self _)⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg hi (fun i _ _ => energy_nn i)).trans
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1]
  apply (Finset.sum_le_sum (fun i _ => energy_le_budget_drop i)).trans
  rw [Finset.sum_range_sub']
  have hc (j : ℕ) : capArea j ≤ capArea 0 :=
    measureReal_mono (cap_anti (Nat.zero_le _)) (cap_finite _)
  have hp (j : ℕ) : 0 ≤ capArea j := measureReal_nonneg
  unfold budget
  linarith [hc 1,hc 2,hp n,hp (n+1),hp (n+2)]

lemma energy_summable : Summable energy := by
  rw [← summable_nat_add_iff 1]
  apply summable_of_sum_range_le (fun i => energy_nn (i+1)) (c := 3 * capArea 0)
  intro n
  have h := energy_sum_le (Finset.Ico 1 (n+1)) (fun _ hi => (Finset.mem_Ico.mp hi).1)
  rw [Finset.sum_Ico_eq_sum_range] at h
  simpa only [Nat.add_sub_cancel, add_comm 1] using h

def blockSize (q m : ℕ) : ℝ := (Finset.Icc q m).card

lemma blockSize_pos {q m : ℕ} (hm : q ≤ m) : 0 < blockSize q m := by
  unfold blockSize
  exact_mod_cast (Finset.card_pos.mpr ⟨q,Finset.mem_Icc.mpr ⟨le_rfl,hm⟩⟩ :
    0 < (Finset.Icc q m).card)

def charge (q m : ℕ) (U : Set ℂ) := sepThree (escaping U m)^2 / blockSize q m

theorem disjoint_blocks {ι : Type*} {q m : ι → ℕ} {U : ι → Set ℂ}
    (hq : ∀ i, 1 ≤ q i) (hm : ∀ i, q i ≤ m i) (ha : ∀ i, TwoArcs (U i) (q i))
    (hd : Pairwise (fun i j => Disjoint (Finset.Icc (q i) (m i)) (Finset.Icc (q j) (m j)))) :
    Summable (fun i => charge (q i) (m i) (U i)) ∧
    ∑' i, charge (q i) (m i) (U i) ≤ 3 * bandConstant (4*π)^2 * capArea 0 := by
  have hn : 0 ≤ fun i => charge (q i) (m i) (U i) := by
    intro i
    exact div_nonneg (sq_nonneg _) (blockSize_pos (hm i)).le
  have finite (s : Finset ι) : ∑ i ∈ s, charge (q i) (m i) (U i) ≤
      3 * bandConstant (4*π)^2 * capArea 0 := by
    let t := fun i => Finset.Icc (q i) (m i)
    have h : ∀ k ∈ s.biUnion t, 1 ≤ k := by
      intro k hk
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hk
      exact (hq i).trans (Finset.mem_Icc.mp hi).1
    have he := energy_sum_le _ h
    rw [Finset.sum_biUnion (show (s : Set ι).PairwiseDisjoint t from
      fun _ _ _ _ hij => hd hij)] at he
    calc
      _ ≤ ∑ i ∈ s, bandConstant (4*π)^2 * ∑ k ∈ t i, energy k := by
        apply Finset.sum_le_sum
        intro i _
        apply (div_le_iff₀ (blockSize_pos (hm i))).2
        rw [mul_right_comm]
        exact sepThree_sq_le (hm i) (ha i)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by ring)
  exact ⟨summable_of_sum_le hn finite,Real.tsum_le_of_sum_le hn finite⟩

def FirstCrossing (U : Set ℂ) (q : ℕ) (η : ℝ) (m : ℕ) : Prop :=
  IsLeast {k | q ≤ k ∧ η < sepThree (escaping U k)} m

theorem common_crossing {c : ℂ} (hc : c ∈ MandelbrotSet)
    (hfail : ¬ Research.LocallyConnectedAtSet MandelbrotSet ⟨c,hc⟩) :
    ∃ η : ℝ, 0 < η ∧ ∀ (q : ℕ) (C : RayCopy c q) (U : Set ℂ),
      Bornology.IsBounded U → (MandelbrotSet ∩ frontier U).Finite →
      C.carrier ⊆ closure U → ∃ m, FirstCrossing U q η m := by
  classical
  have h := mt (locallyConnectedAt_of_small hc) hfail
  push Not at h
  obtain ⟨ε,hε,h⟩ := h
  refine ⟨ε/4,by positivity,?_⟩
  intro q C U hu hf hk
  have he : ε/4 < escapeSup U q := by
    linarith [half_diam_le_escapeSup hu hf hk C.isPreconnected q,h q C]
  have hex : ∃ m, q ≤ m ∧ ε/4 < sepThree (escaping U m) := by
    by_contra! hle
    apply he.not_ge
    apply Real.sSup_le _ (by positivity)
    rintro _ ⟨m,hm,rfl⟩
    exact hle m hm
  exact ⟨Nat.find hex,Nat.find_spec hex,fun _ hm => Nat.find_min' hex hm⟩

theorem summable_crossing_reciprocals {ι : Type*} {q m : ι → ℕ} {U : ι → Set ℂ}
    {η : ℝ} (hη : 0 < η) (hq : ∀ i, 1 ≤ q i) (ha : ∀ i, TwoArcs (U i) (q i))
    (hc : ∀ i, FirstCrossing (U i) (q i) η (m i))
    (hd : Pairwise (fun i j => Disjoint (Finset.Icc (q i) (m i)) (Finset.Icc (q j) (m j)))) :
    Summable (fun i => (blockSize (q i) (m i))⁻¹) := by
  have hm : ∀ i, q i ≤ m i := fun i => (hc i).1.1
  have hs := (disjoint_blocks hq hm ha hd).1.div_const (η^2)
  apply Summable.of_nonneg_of_le (fun i => inv_nonneg.mpr (blockSize_pos (hm i)).le) _ hs
  intro i
  have hp := blockSize_pos (hm i)
  have he : η^2 ≤ sepThree (escaping (U i) (m i))^2 :=
    pow_le_pow_left₀ hη.le (hc i).1.2.le 2
  simp only [charge]
  field_simp
  exact he

end
end MLC.Necklace
