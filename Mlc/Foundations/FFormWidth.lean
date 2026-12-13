import Mlc.Research.ExtremalLength
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# The extremal-width calculus: the modulus form, countable subadditivity, the series law

For the extremal length `extLength m Γ` of `Mlc/Research/ExtremalLength.lean` (a family of curves
given by their length measures, Ahlfors's definition `λ(Γ) = sup_ρ L_ρ(Γ)² / A_ρ`) and the width
`𝒲(Γ) = 1/λ(Γ)`, this file proves:

* `extWidth_eq_iInf`: the width is the **modulus** of the family, `𝒲(Γ) = inf { A(ρ) : ρ Borel,
  L_ρ(μ) ≥ 1 for every curve μ ∈ Γ }` (Ahlfors, *Conformal invariants*, §4-1; Väisälä's definition
  of the modulus), so the two textbook definitions agree;
* `extWidth_mono_of_dominates` (item (i) of the register entry): if every curve of `F` contains a
  curve of `F'` then `𝒲(F) ≤ 𝒲(F')`;
* `extWidth_iUnion_le` (item (ii)): **countable subadditivity** `𝒲(⋃ F_i) ≤ ∑ 𝒲(F_i)`
  (Ahlfors, *Conformal invariants*, Theorem 4-2), with the finite form `extWidth_biUnion_le` and
  `extWidth_union_le`;
* `exists_wide_arc`: a diagram of at most `3p` arcs whose union has width `≥ p K (1/4 - δ₁)` has an
  arc of width `≥ K / 14` when `δ₁ ≤ 1/28` (Dudko–Lyubich, arXiv:2309.02107, §4.3);
* `extLength_series_finset` (item (iv)): the series law for finitely many families in pairwise
  disjoint regions, `λ(Γ) ≥ ∑_j λ(Γ_j)`, the Grötzsch inequality `mod(A) ≥ ∑ mod(A_j)` once the
  crossing curves of `A` are known to contain crossing curves of every `A_j`.

Not proved here: the topological statement that a curve joining the boundary components of `A`
contains a curve joining those of each nested `A_j` (curves are measures in this setting), and
the conformal invariance of item (iii).
-/

namespace MLC.Foundations.Form

open MeasureTheory ENNReal MLC.Research

noncomputable section

variable {α : Type*} [MeasurableSpace α] {m : Measure α}

/-! ### Scaling of metrics -/

lemma rhoArea_const_mul (m : Measure α) (t : ℝ≥0∞) {ρ : α → ℝ≥0∞} (hρ : Measurable ρ) :
    rhoArea m (fun x => t * ρ x) = t ^ 2 * rhoArea m ρ := by
  unfold rhoArea
  simp_rw [mul_pow]
  exact lintegral_const_mul _ (hρ.pow_const 2)

lemma mul_minLength_le (t : ℝ≥0∞) {ρ : α → ℝ≥0∞} (hρ : Measurable ρ) (Γ : Set (Measure α)) :
    t * minLength ρ Γ ≤ minLength (fun x => t * ρ x) Γ := by
  refine le_minLength fun μ hμ => ?_
  calc t * minLength ρ Γ ≤ t * rhoLength ρ μ := by gcongr; exact minLength_le_rhoLength hμ
    _ = rhoLength (fun x => t * ρ x) μ := by
        unfold rhoLength; rw [lintegral_const_mul _ hρ]

/-! ### The modulus form of the width -/

/-- The modulus of a family: the least area of a metric for which every curve has length at
least `1`. -/
def modulus (m : Measure α) (Γ : Set (Measure α)) : ℝ≥0∞ :=
  ⨅ (ρ : α → ℝ≥0∞) (_ : Measurable ρ) (_ : 1 ≤ minLength ρ Γ), rhoArea m ρ

lemma modulus_le {Γ : Set (Measure α)} {ρ : α → ℝ≥0∞} (hρ : Measurable ρ)
    (h1 : 1 ≤ minLength ρ Γ) : modulus m Γ ≤ rhoArea m ρ :=
  iInf₂_le_of_le ρ hρ (iInf_le_of_le h1 le_rfl)

/-- **The width is the modulus**: `𝒲(Γ) = inf { A(ρ) : L_ρ(Γ) ≥ 1 }`. -/
theorem extWidth_eq_iInf (m : Measure α) (Γ : Set (Measure α)) :
    extWidth m Γ = modulus m Γ := by
  apply le_antisymm
  · refine le_iInf₂ fun ρ hρ => le_iInf fun h1 => ?_
    by_cases hA : rhoArea m ρ = ⊤
    · rw [hA]; exact le_top
    have hr := ratio_le_extLength (m := m) (Γ := Γ) hρ (lt_top_iff_ne_top.2 hA)
    have h2 : (rhoArea m ρ)⁻¹ ≤ minLength ρ Γ ^ 2 / rhoArea m ρ := by
      rw [div_eq_mul_inv]
      calc (rhoArea m ρ)⁻¹ = 1 * (rhoArea m ρ)⁻¹ := (one_mul _).symm
        _ ≤ minLength ρ Γ ^ 2 * (rhoArea m ρ)⁻¹ := by
          gcongr
          calc (1 : ℝ≥0∞) = 1 ^ 2 := (one_pow 2).symm
            _ ≤ minLength ρ Γ ^ 2 := by gcongr
    exact ENNReal.inv_le_iff_inv_le.1 (h2.trans hr)
  · unfold extWidth extLength
    simp only [ENNReal.inv_iSup]
    refine le_iInf₂ fun ρ hρ => le_iInf fun hA => ?_
    set L := minLength ρ Γ
    set A := rhoArea m ρ
    by_cases hL0 : L = 0
    · rw [hL0]; simp
    by_cases hLt : L = ⊤
    · -- every curve has infinite length: the modulus is `0`
      have hq : (L ^ 2 / A)⁻¹ = 0 := by
        rw [hLt, ENNReal.inv_eq_zero]
        simp [ENNReal.top_pow, ENNReal.top_div, hA.ne]
      rw [hq]
      by_contra hM
      have hM0 : modulus m Γ ≠ 0 := by simpa using hM
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hM0 hA.ne
      have hn0 : n ≠ 0 := by rintro rfl; simp at hn
      have hle : modulus m Γ ≤ ((n : ℝ≥0∞)⁻¹) ^ 2 * A := by
        rw [← rhoArea_const_mul m _ hρ]
        refine modulus_le (hρ.const_mul _) ?_
        refine le_trans ?_ (mul_minLength_le _ hρ Γ)
        rw [show minLength ρ Γ = ⊤ from hLt, ENNReal.mul_top (by simp)]
        exact le_top
      have hnfin : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
      have hn0' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn0
      have : (n : ℝ≥0∞) * modulus m Γ ≤ A := by
        calc (n : ℝ≥0∞) * modulus m Γ ≤ n * (((n : ℝ≥0∞)⁻¹) ^ 2 * A) := by gcongr
          _ = (n : ℝ≥0∞)⁻¹ * A := by
            rw [pow_two, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hn0' hnfin, one_mul]
          _ ≤ 1 * A := by
            gcongr
            exact ENNReal.inv_le_one.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0)
          _ = A := one_mul A
      exact absurd hn (not_lt.2 this)
    · have hinv : L⁻¹ * L = 1 := ENNReal.inv_mul_cancel hL0 hLt
      have hle : modulus m Γ ≤ (L⁻¹) ^ 2 * A := by
        rw [← rhoArea_const_mul m _ hρ]
        refine modulus_le (hρ.const_mul _) ?_
        rw [← hinv]
        exact mul_minLength_le _ hρ Γ
      refine hle.trans (le_of_eq ?_)
      have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL0
      have hL2t : L ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hLt
      rw [ENNReal.inv_div (Or.inr hL2t) (Or.inr hL2), ← ENNReal.inv_pow, div_eq_mul_inv, mul_comm]

/-! ### (i) monotonicity -/

/-- **Sub-curve monotonicity of the width**: if every curve of `F` contains a curve of `F'`, then
`𝒲(F) ≤ 𝒲(F')`. -/
theorem extWidth_mono_of_dominates {F F' : Set (Measure α)} (h : ∀ μ ∈ F, ∃ ν ∈ F', ν ≤ μ) :
    extWidth m F ≤ extWidth m F' :=
  ENNReal.inv_le_inv.2 (extLength_mono h)

/-! ### (ii) subadditivity -/

/-- **Countable subadditivity of the width**: `𝒲(⋃ F_i) ≤ ∑ 𝒲(F_i)`. -/
theorem extWidth_iUnion_le {ι : Type*} [Countable ι] (F : ι → Set (Measure α)) :
    extWidth m (⋃ i, F i) ≤ ∑' i, extWidth m (F i) := by
  rw [extWidth_eq_iInf]
  simp only [extWidth_eq_iInf]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin => ?_
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable (ε := ε)
    (by exact_mod_cast hε.ne') ι
  have hfin_i : ∀ i, modulus m (F i) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top hfin.ne (ENNReal.le_tsum (f := fun i => modulus m (F i)) i)
  have hchoose : ∀ i, ∃ ρ : α → ℝ≥0∞, Measurable ρ ∧ 1 ≤ minLength ρ (F i) ∧
      rhoArea m ρ < modulus m (F i) + ε' i := by
    intro i
    have hlt : modulus m (F i) < modulus m (F i) + ε' i :=
      ENNReal.lt_add_right (hfin_i i) (by exact_mod_cast (hε'pos i).ne')
    unfold modulus at hlt
    obtain ⟨ρ, hρ⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hρm, hρ⟩ := iInf_lt_iff.1 hρ
    obtain ⟨h1, hρ⟩ := iInf_lt_iff.1 hρ
    exact ⟨ρ, hρm, h1, by simpa [modulus] using hρ⟩
  choose ρ hρm h1 hA using hchoose
  set σ : α → ℝ≥0∞ := fun x => ⨆ i, ρ i x
  have hσ : Measurable σ := Measurable.iSup hρm
  have hlen : 1 ≤ minLength σ (⋃ i, F i) := by
    refine le_minLength fun μ hμ => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hμ
    calc (1 : ℝ≥0∞) ≤ minLength (ρ i) (F i) := h1 i
      _ ≤ rhoLength (ρ i) μ := minLength_le_rhoLength hi
      _ ≤ rhoLength σ μ := lintegral_mono fun x => le_iSup (fun j => ρ j x) i
  have harea : rhoArea m σ ≤ ∑' i, rhoArea m (ρ i) := by
    unfold rhoArea
    rw [← lintegral_tsum fun i => ((hρm i).pow_const 2).aemeasurable]
    refine lintegral_mono fun x => ?_
    rw [ENNReal.iSup_pow_of_ne_zero two_ne_zero]
    exact iSup_le fun i => ENNReal.le_tsum (f := fun j => ρ j x ^ 2) i
  calc modulus m (⋃ i, F i) ≤ rhoArea m σ := modulus_le hσ hlen
    _ ≤ ∑' i, rhoArea m (ρ i) := harea
    _ ≤ ∑' i, (modulus m (F i) + ε' i) := ENNReal.tsum_le_tsum fun i => (hA i).le
    _ = ∑' i, modulus m (F i) + ∑' i, (ε' i : ℝ≥0∞) := ENNReal.tsum_add
    _ ≤ ∑' i, modulus m (F i) + ε := by gcongr

/-- Subadditivity for a finite union. -/
theorem extWidth_biUnion_le {ι : Type*} (s : Finset ι) (F : ι → Set (Measure α)) :
    extWidth m (⋃ i ∈ s, F i) ≤ ∑ i ∈ s, extWidth m (F i) := by
  have h := extWidth_iUnion_le (m := m) (fun i : s => F i)
  rw [tsum_fintype] at h
  have e : (⋃ i ∈ s, F i) = ⋃ i : s, F i := by
    ext μ; simp
  rw [e]
  refine h.trans (le_of_eq ?_)
  exact Finset.sum_coe_sort s (fun i => extWidth m (F i))

/-- Subadditivity for two families. -/
theorem extWidth_union_le (F₁ F₂ : Set (Measure α)) :
    extWidth m (F₁ ∪ F₂) ≤ extWidth m F₁ + extWidth m F₂ := by
  have h := extWidth_iUnion_le (m := m) (fun b : Bool => if b then F₁ else F₂)
  rw [tsum_fintype, Fintype.sum_bool] at h
  have e : (⋃ b : Bool, if b then F₁ else F₂) = F₁ ∪ F₂ := by
    ext μ; simp [Bool.exists_bool, or_comm]
  simpa [e] using h

/-- Non-vacuity of the subadditivity: the width of the empty family is `0`. -/
theorem extWidth_empty : extWidth m (∅ : Set (Measure α)) = 0 := by
  rw [extWidth_eq_iInf]
  refine le_antisymm ?_ zero_le
  calc modulus m ∅ ≤ rhoArea m 0 := modulus_le measurable_zero (by simp [minLength])
    _ = 0 := rhoArea_zero m

/-- **The diagram pigeonhole** (Dudko–Lyubich, arXiv:2309.02107, §4.3): a diagram of at most `3p`
arcs (`p ≥ 1`) whose union has width at least `p K (1/4 - δ₁)`, with `δ₁ ≤ 1/28`, has an arc of
width at least `K / 14`. -/
theorem exists_wide_arc {ι : Type*} (s : Finset ι) (F : ι → Set (Measure α)) {p : ℕ}
    (hp : 1 ≤ p) (hcard : s.card ≤ 3 * p) {K δ₁ : ℝ} (hK : 0 < K) (hδ : δ₁ ≤ 1 / 28)
    (hW : ENNReal.ofReal (p * K * (1 / 4 - δ₁)) ≤ extWidth m (⋃ i ∈ s, F i)) :
    ∃ i ∈ s, ENNReal.ofReal (K / 14) ≤ extWidth m (F i) := by
  by_contra hno
  push_neg at hno
  have hs : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, extWidth_empty,
      nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hW
    have : (0 : ℝ) < p := by exact_mod_cast hp
    have : (0 : ℝ) < p * K * (1 / 4 - δ₁) := by
      have : (0 : ℝ) < 1 / 4 - δ₁ := by linarith
      positivity
    linarith
  have hsum : ∑ i ∈ s, extWidth m (F i) < ∑ i ∈ s, ENNReal.ofReal (K / 14) :=
    ENNReal.sum_lt_sum_of_nonempty hs hno
  have hconst : ∑ i ∈ s, ENNReal.ofReal (K / 14) ≤ ENNReal.ofReal (3 * p * (K / 14)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (by positivity)]
    gcongr
    rw [show (3 : ℝ) * p = ((3 * p : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
    exact_mod_cast hcard
  have hcmp : ENNReal.ofReal (3 * p * (K / 14)) ≤ ENNReal.ofReal (p * K * (1 / 4 - δ₁)) := by
    apply ENNReal.ofReal_le_ofReal
    have hpK : (0 : ℝ) ≤ p * K := by positivity
    nlinarith [mul_nonneg hpK (by linarith : (0 : ℝ) ≤ 1 / 28 - δ₁)]
  have := (extWidth_biUnion_le (m := m) s F).trans_lt (hsum.trans_le (hconst.trans hcmp))
  exact absurd hW (not_le.2 this)

/-! ### (iv) the series law for finitely many families -/

/-- **The series law for finitely many families** (Grötzsch): let the curves of `Γ j` live in
pairwise disjoint measurable regions `Ω j` (`j ∈ s`), and let every curve of `Γ` contain a curve
of every `Γ j` (its length measure dominates a sum `∑_j μ_j`, `μ_j ∈ Γ j`). Then
`∑_j λ(Γ_j) ≤ λ(Γ)`. -/
theorem extLength_series_finset {ι : Type*} (s : Finset ι) {Γ : Set (Measure α)}
    {Γs : ι → Set (Measure α)} {Ω : ι → Set α} (hΩ : ∀ j ∈ s, MeasurableSet (Ω j))
    (hdisj : (s : Set ι).PairwiseDisjoint Ω) (hsupp : ∀ j ∈ s, ∀ μ ∈ Γs j, μ (Ω j)ᶜ = 0)
    (h : ∀ μ ∈ Γ, ∃ ν : ι → Measure α, (∀ j ∈ s, ν j ∈ Γs j) ∧ ∑ j ∈ s, ν j ≤ μ) :
    ∑ j ∈ s, extLength m (Γs j) ≤ extLength m Γ := by
  classical
  induction s using Finset.induction_on generalizing Γ with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ j ∈ s, j ∈ insert a s := fun j hj => Finset.mem_insert_of_mem hj
    -- the family of the sums over `s`
    set Γ₂ : Set (Measure α) :=
      {μ | ∃ ν : ι → Measure α, (∀ j ∈ s, ν j ∈ Γs j) ∧ ∑ j ∈ s, ν j = μ}
    have hΩ₂ : MeasurableSet (⋃ j ∈ s, Ω j) :=
      Finset.measurableSet_biUnion s fun j hj => hΩ j (hs j hj)
    have hdisj' : Disjoint (Ω a) (⋃ j ∈ s, Ω j) := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_coe.2 (hs j hj))
        (fun hja => ha (hja ▸ hj))
    have hsupp₂ : ∀ μ ∈ Γ₂, μ (⋃ j ∈ s, Ω j)ᶜ = 0 := by
      rintro μ ⟨ν, hν, rfl⟩
      rw [Measure.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      exact measure_mono_null (Set.compl_subset_compl.2 (Set.subset_iUnion₂ j hj))
        (hsupp j (hs j hj) (ν j) (hν j hj))
    have ih' : ∑ j ∈ s, extLength m (Γs j) ≤ extLength m Γ₂ :=
      ih (fun j hj => hΩ j (hs j hj)) (hdisj.subset (Finset.coe_subset.2 (Finset.subset_insert a s)))
        (fun j hj => hsupp j (hs j hj)) (fun μ hμ => by
          obtain ⟨ν, hν, rfl⟩ := hμ
          exact ⟨ν, hν, le_rfl⟩)
    have hser : extLength m (Γs a) + extLength m Γ₂ ≤ extLength m Γ := by
      refine extLength_series (hΩ a (Finset.mem_insert_self a s)) hΩ₂ hdisj'
        (hsupp a (Finset.mem_insert_self a s)) hsupp₂ fun μ hμ => ?_
      obtain ⟨ν, hν, hle⟩ := h μ hμ
      refine ⟨ν a, hν a (Finset.mem_insert_self a s), ∑ j ∈ s, ν j,
        ⟨ν, fun j hj => hν j (hs j hj), rfl⟩, ?_⟩
      rwa [Finset.sum_insert ha] at hle
    rw [Finset.sum_insert ha]
    exact (add_le_add le_rfl ih').trans hser

end

end MLC.Foundations.Form
