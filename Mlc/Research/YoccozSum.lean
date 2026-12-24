import Mlc.Research.YoccozCount
import Mlc.Foundations.FDynPuzzleSingle

/-!
# The sum of the inverse degrees is infinite

Let the orbit of the critical point be in all the domains, let no `z_j`, `j ≥ 1`, be in all the pieces `P_n(0)`, and let infinitely many critical rings be
genuine. Then for some depth `N` the sum of `2^{-critCount B N k c}` over the `k` with a genuine ring of depth `N + k + 1` at `0` is infinite
(`exists_divergent_count`).

* Recurrent case: the count of a strict child is at most the count of the parent plus one (`countS_child`), so the sum over the tree of the
  descendants is infinite by `Tableau.tableau_tsum_modulus_top_good`. No generation of the tree is used, unlike in the proof on paper.
* The other case: the counts are bounded.

This is Lemma 6 of `docs/plans/yoccoz_theorem_proof.md`, step Y5 of `docs/plans/yoccoz_theorem.md`.
-/

open Complex Filter Topology Set Metric
open scoped ENNReal

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-- The number of the critical pieces, in terms of the semi-critical depths: `N = e - 1`, `k = q - e`. -/
def countS (sd : ℕ → ℕ) (e q : ℕ) : Finset ℕ := (Finset.range (q - e)).filter fun i => q - 1 - i < sd (i + 1)

/-- **The count of a strict child.** -/
lemma countS_child {sd : ℕ → ℕ} (hT : Tableau.RuleT sd) {e p N : ℕ} (hep : e ≤ p) (hS : Tableau.Strict sd p N) :
    (countS sd e (p + N)).card ≤ (countS sd e p).card + 1 := by
  obtain ⟨h1, h2, h3⟩ := hS
  have hsub : countS sd e (p + N) ⊆ insert (N - 1) ((countS sd e p).image (· + N)) := by
    intro i hi
    simp only [countS, Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_insert, Finset.mem_image]
    rcases lt_trichotomy (i + 1) N with h | h | h
    · have := h3 (i + 1) (by omega) h; omega
    · left; omega
    · right
      obtain ⟨t, rfl⟩ : ∃ t, i = t + N := ⟨i - N, by omega⟩
      refine ⟨t, ?_, rfl⟩
      simp only [countS, Finset.mem_filter, Finset.mem_range]
      have h4 := (hT N (t + 1) p h1 (by omega) (by omega) (by omega)).1 (by rw [show N + (t + 1) = t + N + 1 by omega]; omega)
      exact ⟨by omega, by omega⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))

lemma piece_symm {B : PuzzleBase c} {n : ℕ} {x y : ℂ} (hy : y ∈ B.piece n x) (hx : x ∈ B.domain n) : x ∈ B.piece n y := by
  rw [B.piece_eq_of_mem hy]; exact B.mem_piece_self hx

/-- The count of the critical pieces in terms of the semi-critical depths. -/
lemma critCount_eq_card (B : PuzzleBase c) (hy : ∀ N, (0 : ℂ) ∈ B.domain N) {sd : ℕ → ℕ}
    (hsd : ∀ j, 1 ≤ j → ∀ n, (fc c)^[j] 0 ∈ B.piece n 0 ↔ n < sd j) (N k : ℕ) :
    critCount B N k c = ((Finset.range k).filter fun i => N + k - i < sd (i + 1)).card := by
  classical
  unfold critCount
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (fc c)^[i] c = (fc c)^[i + 1] 0 := by rw [Function.iterate_succ_apply, fc_zero_eq]
  have hd : (fc c)^[i + 1] 0 ∈ B.domain (N + k - i) := PuzzleBase.iterate_mem_domain (hy _)
  have : (0 : ℂ) ∈ B.piece (N + k - i) ((fc c)^[i] c) ↔ N + k - i < sd (i + 1) := by
    rw [e, ← hsd (i + 1) (by omega)]
    exact ⟨fun h => piece_symm h hd, fun h => piece_symm h (hy _)⟩
  simp only [this]

/-- **The sum of the inverse degrees over the genuine rings is infinite** for some depth `N`. -/
theorem exists_divergent_count (B : PuzzleBase c) (hy : ∀ N, (0 : ℂ) ∈ B.domain N) {sd : ℕ → ℕ}
    (hsd : ∀ j, 1 ≤ j → ∀ n, (fc c)^[j] 0 ∈ B.piece n 0 ↔ n < sd j) (hT : Tableau.RuleT sd) (hA : Tableau.RuleA sd)
    (hgood : ∀ X, ∃ n, X ≤ n ∧ B.NestedAt n 0) :
    ∃ N : ℕ, ∑' k : ℕ, (open scoped Classical in if B.NestedAt (N + k + 1) 0 then ((2 : ℝ≥0∞) ^ critCount B N k c)⁻¹ else 0) = ⊤ := by
  classical
  by_cases hrec : ∀ Bd X : ℕ, ∃ j, X ≤ j ∧ Bd ≤ sd j
  · -- recurrent
    obtain ⟨e, he, hGe⟩ := hgood (sd 1 + 1)
    set m : ℕ → ℝ≥0∞ := fun q => if e ≤ q ∧ B.NestedAt q 0 then ((2 : ℝ≥0∞) ^ (countS sd e q).card)⁻¹ else 0 with hm
    have hchild : ∀ p N, 1 ≤ p → (e ≤ p ∧ B.NestedAt p 0) → Tableau.Strict sd p N → (e ≤ p + N ∧ B.NestedAt (p + N) 0) := by
      rintro p N _ ⟨hep, hn⟩ hS
      have hret : (fc c)^[N] 0 ∈ B.piece (p + 1) 0 := (hsd N hS.1 (p + 1)).2 (by have := hS.2.1; omega)
      exact ⟨by omega, PuzzleBase.NestedAt.of_iterate (hy _) (hn.congr hret (hy _))⟩
    have hsum := Tableau.tableau_tsum_modulus_top_good hT hA hrec (m := m) (fun q => e ≤ q ∧ B.NestedAt q 0) hchild
      (fun p N hp hG hS => by
        have hG' := hchild p N hp hG hS
        simp only [hm, ite_eq_left hG, ite_eq_left hG']
        have h1 := countS_child hT hG.1 hS
        calc ((2 : ℝ≥0∞) ^ (countS sd e p).card)⁻¹ = 2 * ((2 : ℝ≥0∞) ^ ((countS sd e p).card + 1))⁻¹ := by
              rw [pow_succ, ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num)), mul_comm, mul_assoc,
                ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
          _ ≤ 2 * ((2 : ℝ≥0∞) ^ (countS sd e (p + N)).card)⁻¹ := by
              gcongr
              norm_num)
      (fun d hd => by simp only [hm, ite_eq_left hd]; exact ENNReal.inv_ne_zero.2 (by finiteness)) (q := e) (by omega) ⟨le_rfl, hGe⟩
    refine ⟨e - 1, ?_⟩
    have hinj : Function.Injective fun k : ℕ => e + k := add_right_injective e
    rw [← hinj.tsum_eq (f := m) (fun q hq => by
      by_contra hno
      refine hq ?_
      have : ¬ e ≤ q := fun h => hno ⟨q - e, by show e + (q - e) = q; omega⟩
      simp only [hm]; rw [ite_eq_right (fun h => this h.1)])] at hsum
    rw [← hsum]
    refine tsum_congr fun k => ?_
    have e1 : e - 1 + k + 1 = e + k := by omega
    have e2 : critCount B (e - 1) k c = (countS sd e (e + k)).card := by
      rw [critCount_eq_card B hy hsd, countS, show e + k - e = k by omega, show e - 1 + k = e + k - 1 by omega]
    simp only [hm, e1, e2, Nat.le_add_right, true_and]
  · -- not recurrent
    push Not at hrec
    obtain ⟨N, X, hX⟩ := hrec
    refine ⟨N, ?_⟩
    have hcount : ∀ k, critCount B N k c ≤ X := fun k => by
      rw [critCount_eq_card B hy hsd]
      refine (Finset.card_le_card (t := Finset.range X) fun i hi => ?_).trans (Finset.card_range X).le
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_range]
      by_contra h
      have := hX (i + 1) (by omega)
      omega
    set J : Set ℕ := {k | B.NestedAt (N + k + 1) 0} with hJ
    have hJinf : J.Infinite := Set.infinite_of_forall_exists_gt fun Y => by
      obtain ⟨n, hn, hnn⟩ := hgood (N + Y + 2)
      exact ⟨n - N - 1, by show B.NestedAt (N + (n - N - 1) + 1) 0; rwa [show N + (n - N - 1) + 1 = n by omega], by omega⟩
    have : Infinite J := hJinf.to_subtype
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ∑' _ : J, ((2 : ℝ≥0∞) ^ X)⁻¹ := (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.inv_ne_zero.2 (by finiteness))).symm
      _ ≤ ∑' k : J, (if B.NestedAt (N + (k : ℕ) + 1) 0 then ((2 : ℝ≥0∞) ^ critCount B N k c)⁻¹ else 0) := tsum_le_tsum fun k => by
          rw [ite_eq_left (show B.NestedAt (N + (k : ℕ) + 1) 0 from k.2)]
          gcongr
          · norm_num
          · exact hcount k
      _ ≤ _ := tsum_comp_le_tsum_of_injective (f := fun k : J => (k : ℕ)) Subtype.val_injective
          (fun k : ℕ => if B.NestedAt (N + k + 1) 0 then ((2 : ℝ≥0∞) ^ critCount B N k c)⁻¹ else 0)

end

end MLC.Quadratic
