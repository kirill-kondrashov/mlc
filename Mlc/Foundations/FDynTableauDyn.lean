import Mlc.Foundations.FDynTableauComb
import Mlc.Foundations.FDynPuzzleTableau
import Mlc.Foundations.FDynPuzzleShrink
import Mlc.Foundations.FDynPuzzleDepth0
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# The tableau of the critical orbit: the puzzle satisfies the rules

The combinatorics of `FDynTableauComb.lean` is stated for a function `sd : ℕ → ℕ`, the
*semi-critical depth* of the column `j`: `z_j = f^j(0) ∈ P_n(0) ⟺ n < sd j`. Over a ray datum, the
nested critical pieces `P_n(0)` give such a function as soon as the orbit point `z_j` does not lie in
all the pieces (`exists_semiCritDepth`), and it satisfies the two rules of the tableau
(`tableau_rules_of_puzzle`: `puzzle_tableau_rule` and `puzzle_child_preimage`). A strict child
(`Tableau.Strict`) gives a ring of at least half the modulus of the parent
(`puzzle_ring_modulus_strict_child`, from `puzzle_ring_modulus_child`). With the divergence of the
sum of the moduli of the excellent descendants (`tableau_tsum_modulus_top`) and the shrinking of
divergent moduli (`puzzle_shrinks_of_divergent_moduli`), the pieces around the critical point
shrink as soon as the critical orbit is recurrent, leaves every nested piece, and has an excellent
depth (`puzzle_shrinks_of_excellent_depth`).
-/

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- The pieces around a point of every domain decrease with the depth. -/
lemma piece_anti {m n : ℕ} (hmn : m ≤ n) {x : ℂ} (hx : x ∈ B.domain n) :
    B.piece n x ⊆ B.piece m x := by
  induction n, hmn using Nat.le_induction with
  | base => exact subset_rfl
  | succ n hmn ih => exact (B.piece_succ_subset hx).trans (ih (B.domain_succ_subset n hx))

end PuzzleBase

/-- **The semi-critical depth of the orbit of the critical point**, for any puzzle with `0` in every domain. -/
theorem PuzzleBase.exists_semiCritDepth {c : ℂ} (B : PuzzleBase c) (hy : ∀ N, (0 : ℂ) ∈ B.domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ B.piece n 0) :
    ∃ sd : ℕ → ℕ, ∀ j, 1 ≤ j → ∀ n, (fc c)^[j] 0 ∈ B.piece n 0 ↔ n < sd j := by
  classical
  have : ∀ j, 1 ≤ j → ∃ s : ℕ, ∀ n, (fc c)^[j] 0 ∈ B.piece n 0 ↔ n < s := by
    intro j hj
    have hex := hfin j hj
    refine ⟨Nat.find hex, fun n => ⟨fun hn => ?_, fun hlt => ?_⟩⟩
    · by_contra hlt
      exact Nat.find_spec hex (B.piece_anti (not_lt.1 hlt) (hy n) hn)
    · by_contra hnot
      exact Nat.find_min hex hlt hnot
  choose! sd hsd using this
  exact ⟨sd, hsd⟩

/-- **The two rules of the tableau**, for any puzzle in which `f` is injective on the pieces that do not lie over the critical value. -/
theorem PuzzleBase.tableau_rules {c : ℂ} (B : PuzzleBase c)
    (hB : ∀ n x, x ∈ B.domain (n + 1) → c ∉ B.piece n (fc c x) → Set.InjOn (fc c) (B.piece (n + 1) x)) {sd : ℕ → ℕ}
    (hsd : ∀ j, 1 ≤ j → ∀ n, (fc c)^[j] 0 ∈ B.piece n 0 ↔ n < sd j) : Tableau.RuleT sd ∧ Tableau.RuleA sd := by
  refine ⟨fun i t s hi ht hts hs => ?_, fun q N m hN hm hqN hdiag hm1 hm2 => ?_⟩
  · have hmem := (hsd i hi s).2 hs
    have key := puzzle_tableau_rule B hts hmem
    rw [← hsd (i + t) (by omega) (s - t), ← hsd t ht (s - t)]
    exact key
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hret : (fc c)^[M + 1] 0 ∈ B.piece (q + 1) 0 :=
      (hsd (M + 1) hN (q + 1)).2 (by omega)
    have huni : ∀ i, 0 < i → i ≤ M → (fc c)^[i] 0 ∉ B.piece (q + M + 1 - i) 0 := by
      intro i hi0 hiM hmem
      have h1 := (hsd i hi0 _).1 hmem
      have h2 := hdiag i hi0 (by omega)
      omega
    have hw : (fc c)^[m] 0 ∈ B.piece (q + M + 1) 0 :=
      (hsd m hm _).2 (by omega)
    have hwN : (fc c)^[M + 1] ((fc c)^[m] 0) ∈ B.piece (q + 1) 0 := by
      rw [← Function.iterate_add_apply]
      have : m + (M + 1) = M + 1 + m := by omega
      rw [this] at hm2
      exact (hsd (M + 1 + m) (by omega) (q + 1)).2 (by omega)
    have := (hsd m hm (q + M + 2)).1 (B.child_preimage hB hret huni hw hwN)
    omega

/-- **The semi-critical depth of the orbit of the critical point.** Over a ray datum with `0` in
every domain: if no orbit point `z_j`, `j ≥ 1`, lies in all the pieces `P_n(0)`, there is a function
`sd` with `z_j ∈ P_n(0) ⟺ n < sd j` for `j ≥ 1`. -/
theorem exists_semiCritDepth {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ)
    {ρ : ℝ} (hρ : 0 < ρ) (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (d.toBase h hρ).piece n 0) :
    ∃ sd : ℕ → ℕ, ∀ j, 1 ≤ j → ∀ n,
      (fc c)^[j] 0 ∈ (d.toBase h hρ).piece n 0 ↔ n < sd j :=
  (d.toBase h hρ).exists_semiCritDepth hy hfin

/-- **The two rules of the tableau hold for the critical orbit of the puzzle.** -/
theorem tableau_rules_of_puzzle {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {sd : ℕ → ℕ}
    (hsd : ∀ j, 1 ≤ j → ∀ n, (fc c)^[j] 0 ∈ (d.toBase h hρ).piece n 0 ↔ n < sd j) :
    Tableau.RuleT sd ∧ Tableau.RuleA sd :=
  (d.toBase h hρ).tableau_rules (fun n _ hx hcr => puzzle_piece_injOn h hc d hρ n hx hcr) hsd

/-- **A strict child has at least half the modulus of its parent.** -/
theorem puzzle_ring_modulus_strict_child {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N)
    (hint : ∀ j, closure ((d.toBase h hρ).piece 1 ((fc c)^[j] 0)) ∩ d.Γ = ∅) {sd : ℕ → ℕ}
    (hsd : ∀ j, 1 ≤ j → ∀ n, (fc c)^[j] 0 ∈ (d.toBase h hρ).piece n 0 ↔ n < sd j) {p N : ℕ}
    (hp : 1 ≤ p) (hS : Tableau.Strict sd p N) :
    (d.toBase h hρ).ringMod p 0 ≤ 2 * (d.toBase h hρ).ringMod (p + N) 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  obtain ⟨hN, hNH, hdiag⟩ := hS
  have hret : (fc c)^[N] 0 ∈ (d.toBase h hρ).piece (n + 2) 0 :=
    (hsd N hN (n + 2)).2 (by omega)
  have huni : ∀ i, 0 < i → i < N → (fc c)^[i] 0 ∉ (d.toBase h hρ).piece (n + N - i) 0 := by
    intro i hi0 hiN hmem
    have h1 := (hsd i hi0 _).1 hmem
    have h2 := hdiag i hi0 hiN
    omega
  have := puzzle_ring_modulus_child h hc d hρ hN (hy _) hint hret huni
  rw [show n + 1 + N = n + N + 1 by omega]
  exact this

/-- **The pieces around the critical point shrink when the critical orbit is recurrent, leaves
every nested piece, and the tableau has an excellent depth** (stage S5, conditional route). Over a ray
datum `d`: let `0` lie in every domain, let the closures of the depth-`1` pieces around the critical
orbit miss the rays, let no point `z_j`, `j ≥ 1`, of the critical orbit lie in all the pieces `P_n(0)`
(the critical orbit does not hit the nest: the non-renormalizable case), let it return to every
`P_n(0)` after every time (recurrence), and let `e ≥ 1` be a depth with no `z_j` in the double ring
`P_{e-1}(0) ∖ P_{e+1}(0)` (an excellent annulus). Then every connected subset of `⋂ P_n(0)` has at
most one point. -/
theorem puzzle_shrinks_of_excellent_depth {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N)
    (hint : ∀ j, closure ((d.toBase h hρ).piece 1 ((fc c)^[j] 0)) ∩ d.Γ = ∅)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (d.toBase h hρ).piece n 0)
    (hrecur : ∀ n X, ∃ j, X ≤ j ∧ (fc c)^[j] 0 ∈ (d.toBase h hρ).piece n 0)
    {e : ℕ} (he : 1 ≤ e)
    (hexc : ∀ j, 1 ≤ j → (fc c)^[j] 0 ∈ (d.toBase h hρ).piece (e - 1) 0 →
      (fc c)^[j] 0 ∈ (d.toBase h hρ).piece (e + 1) 0)
    {E : Set ℂ} (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j 0) :
    E.Subsingleton := by
  obtain ⟨sd, hsd⟩ := exists_semiCritDepth h d hρ hy hfin
  obtain ⟨hT, hA⟩ := tableau_rules_of_puzzle h hc d hρ hsd
  have hrec : ∀ B X : ℕ, ∃ j, X ≤ j ∧ B ≤ sd j := by
    intro B X
    obtain ⟨j, hj, hjm⟩ := hrecur B (max X 1)
    refine ⟨j, le_trans (le_max_left _ _) hj, ?_⟩
    have := (hsd j (le_trans (le_max_right _ _) hj) B).1 hjm
    omega
  have hEx : Tableau.Excellent sd e := by
    intro j hj
    constructor
    · intro hjs
      have h1 := (hsd j hj (e - 1)).2 (by omega)
      have h2 := (hsd j hj (e + 1)).1 (hexc j hj h1)
      omega
    · intro hjs
      have h1 := (hsd j hj (e - 1)).2 (by omega)
      have h2 := (hsd j hj (e + 1)).1 (hexc j hj h1)
      omega
  have hpos : (d.toBase h hρ).ringMod e 0 ≠ 0 :=
    ((puzzle_ring_modulus_pos h d hρ (hy (e + 1)) (hint e))).ne'
  have hdiv : ∑' j, (d.toBase h hρ).ringMod j 0 = ⊤ :=
    Tableau.tableau_tsum_modulus_top hT hA hrec
      (fun p N hp hS => puzzle_ring_modulus_strict_child h hc d hρ hy hint hsd hp hS) he hEx hpos
  exact puzzle_shrinks_of_divergent_moduli h d hρ hy hint hdiv hE hEP

/-- **The pieces around the critical point shrink when the critical orbit is recurrent and leaves
every nested piece** (stage S5, Milnor's `(d)` included). The same hypotheses as
`puzzle_shrinks_of_excellent_depth`, without the excellent depth: either some depth is excellent, or
every depth above the semi-critical depth of the critical value has two strict children
(`tableau_two_children_or_excellent`), and in both cases the moduli have an infinite sum. -/
theorem puzzle_shrinks_of_recurrent {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N)
    (hint : ∀ j, closure ((d.toBase h hρ).piece 1 ((fc c)^[j] 0)) ∩ d.Γ = ∅)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (d.toBase h hρ).piece n 0)
    (hrecur : ∀ n X, ∃ j, X ≤ j ∧ (fc c)^[j] 0 ∈ (d.toBase h hρ).piece n 0)
    {E : Set ℂ} (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j 0) :
    E.Subsingleton := by
  obtain ⟨sd, hsd⟩ := exists_semiCritDepth h d hρ hy hfin
  obtain ⟨hT, hA⟩ := tableau_rules_of_puzzle h hc d hρ hsd
  have hrec : ∀ B X : ℕ, ∃ j, X ≤ j ∧ B ≤ sd j := by
    intro B X
    obtain ⟨j, hj, hjm⟩ := hrecur B (max X 1)
    refine ⟨j, le_trans (le_max_left _ _) hj, ?_⟩
    have := (hsd j (le_trans (le_max_right _ _) hj) B).1 hjm
    omega
  have hdiv : ∑' j, (d.toBase h hρ).ringMod j 0 = ⊤ :=
    Tableau.tableau_tsum_modulus_top_of_rules hT hA hrec
      (fun p N hp hS => puzzle_ring_modulus_strict_child h hc d hρ hy hint hsd hp hS)
      (fun e => ((puzzle_ring_modulus_pos h d hρ (hy (e + 1)) (hint e))).ne')
  exact puzzle_shrinks_of_divergent_moduli h d hρ hy hint hdiv hE hEP

/-- The preimage of a point by an iterate of `z ↦ z² + c` is finite. -/
lemma fc_iterate_preimage_finite (c : ℂ) (n : ℕ) (p : ℂ) : {x : ℂ | (fc c)^[n] x = p}.Finite := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have hsub : {x : ℂ | (fc c)^[n + 1] x = p} ⊆
        ⋃ w ∈ {w : ℂ | (fc c)^[n] w = p}, {x : ℂ | fc c x = w} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hx ⊢
      exact ⟨fc c x, by rwa [← Function.iterate_succ_apply], rfl⟩
    refine Set.Finite.subset ((ih p).biUnion fun w _ => ?_) hsub
    obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (w - c)
    refine (Set.toFinite {r, -r}).subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq, fc] at hx
    have : x ^ 2 = r ^ 2 := by linear_combination hx + hr
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h1 | h1 <;> simp [h1]

/-- **The pieces around the critical point shrink at every critical orbit leaving the nest** (stage
S3, conditional route, recurrence removed). Over a ray datum `d`, with `0` in every domain, the
closures of the depth-`1` pieces around the critical orbit missing the rays, and no point `z_j`, `j ≥ 1`, of the critical orbit in all the pieces `P_n(0)`: every connected
subset of `⋂ P_n(0)` has at most one point. If the critical orbit is recurrent, this is
`puzzle_shrinks_of_recurrent` (the combinatorics of the tableau); if not, the orbit from some time on
avoids a piece `P_n(0)`, the pieces around the point `z_X` shrink by `puzzle_shrinks_of_nonrecurrent`,
and `f^X` pulls the shrinking back to `0` (the preimage of a point is finite). -/
theorem puzzle_shrinks_of_critical_orbit {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N)
    (hint : ∀ j, closure ((d.toBase h hρ).piece 1 ((fc c)^[j] 0)) ∩ d.Γ = ∅)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (d.toBase h hρ).piece n 0)
    {E : Set ℂ} (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j 0) :
    E.Subsingleton := by
  by_cases hrecur : ∀ n X, ∃ j, X ≤ j ∧ (fc c)^[j] 0 ∈ (d.toBase h hρ).piece n 0
  · exact puzzle_shrinks_of_recurrent h hc d hρ hy hint hfin hrecur hE hEP
  · push Not at hrecur
    obtain ⟨n, X, hnX⟩ := hrecur
    set B := d.toBase h hρ with hB
    -- the orbit from the time `X` on never enters `P_{n+1}(0)`
    have hy' : ∀ N, (fc c)^[X] 0 ∈ B.domain N := fun N =>
      PuzzleBase.iterate_mem_domain (a := N) (i := X) (hy _)
    have hint' : ∀ j, closure (B.piece 1 ((fc c)^[j] ((fc c)^[X] 0))) ∩ d.Γ = ∅ := fun j => by
      rw [← Function.iterate_add_apply]; exact hint _
    have hnr : ∀ i, c ∉ B.piece n ((fc c)^[i + 1] ((fc c)^[X] 0)) := by
      intro i hci
      have e : (fc c)^[i + 1] ((fc c)^[X] 0) = fc c ((fc c)^[i + X] 0) := by
        rw [← Function.iterate_add_apply, Nat.add_right_comm, Function.iterate_succ_apply']
      rw [e, B.critical_value_mem_piece_iff] at hci
      exact hnX (i + X) (by omega) (B.piece_anti (Nat.le_succ n) (hy _) hci)
    -- the pieces around `z_X` shrink
    have hsub : ((fc c)^[X] '' E).Subsingleton := by
      refine puzzle_shrinks_of_nonrecurrent h hc d hρ (puzzle_depth0_finite h d hρ) hy' hint' hnr
        (hE.image _ (Continuous.continuousOn ?_)) fun j => ?_
      · exact (continuous_fc c).iterate X
      · rintro _ ⟨x, hx, rfl⟩
        have := B.image_piece_iterate_le (s := j + X) (t := X) (by omega) (x := 0) (hy _)
        rw [Nat.add_sub_cancel] at this
        rw [← this]
        exact ⟨x, hEP _ hx, rfl⟩
    -- pull back by the finite preimage
    by_cases hne : E.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hfinE : E.Finite := (fc_iterate_preimage_finite c X ((fc c)^[X] x₀)).subset fun x hx =>
        hsub ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩
      exact hfinE.countable.isTotallyDisconnected E subset_rfl hE
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]; exact Set.subsingleton_empty

end

end MLC.Quadratic
