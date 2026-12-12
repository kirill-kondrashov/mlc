import Mlc.Foundations.FDynTableauDyn

/-!
# Genuine critical rings in place of the interior condition

The transport of the modulus along an orbit (tenth brick) and the halving by a child (sixteenth
brick) assume the *interior condition* at every orbit point: the closure of the depth-`1` piece
around `f^j y` misses the rays. That condition fails in the simplest examples (at `c = −2` for
`j = 0, 1`: the closures of `P_1(0)` and `P_1(c)` contain `α`). What the inequalities use is only
the compact containment of the pieces at the depths involved, and those containments follow from
the containment at the start of the orbit: `f^i` is a closed map, so

  `closure P_{n+1}(y) ⊆ P_n(y)  ⟹  closure P_{n+1-i}(f^i y) ⊆ P_{n-i}(f^i y)`  (`NestedAt.iterate`).

Hence the critical rings being genuine annuli from some depth `N₀` on,
`closure P_{n+1}(0) ⊆ P_n(0)` for `n ≥ N₀`, replaces the interior condition at all orbit points in
the recurrent shrinking theorem (`puzzle_shrinks_of_recurrent_nested`).
-/

open Complex Filter Topology Set
open scoped ENNReal

namespace MLC.Quadratic

noncomputable section

/-- An iterate of `z ↦ z² + c` is a proper map. -/
lemma isProperMap_iterate_fc (c : ℂ) (n : ℕ) : IsProperMap (fc c)^[n] := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_iterate_fc c n, fun K hK => ?_⟩
  have hbd : ∀ (n : ℕ) (S : Set ℂ), Bornology.IsBounded S →
      Bornology.IsBounded ((fc c)^[n] ⁻¹' S) := by
    intro n
    induction n with
    | zero => intro S hS; simpa using hS
    | succ n ih =>
      intro S hS
      rw [Function.iterate_succ, Set.preimage_comp]
      exact isBounded_preimage_fc c (ih S hS)
  exact Metric.isCompact_of_isClosed_isBounded
    (hK.isClosed.preimage (continuous_iterate_fc c n)) (hbd n K hK.isBounded)

lemma isClosedMap_iterate_fc (c : ℂ) (n : ℕ) : IsClosedMap (fc c)^[n] :=
  (isProperMap_iterate_fc c n).isClosedMap

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- The ring `P_n(y) ∖ closure P_{n+1}(y)` is a genuine annulus: the closure of the inner piece lies
in the outer one. -/
def NestedAt (n : ℕ) (y : ℂ) : Prop := closure (B.piece (n + 1) y) ⊆ B.piece n y

/-- The interior condition at `f^n y` gives the compact containment at depth `n`. -/
lemma nestedAt_of_interior {n : ℕ} {y : ℂ} (hy : y ∈ B.domain (n + 1))
    (hΓ : closure (B.piece 1 ((fc c)^[n] y)) ∩ B.Γ = ∅) : B.NestedAt n y :=
  B.closure_piece_succ_subset hy hΓ

/-- **A genuine ring is carried to a genuine ring by the dynamics.** -/
lemma NestedAt.iterate {B : PuzzleBase c} {n : ℕ} {y : ℂ} (hn : B.NestedAt n y)
    (hy : y ∈ B.domain (n + 1)) {i : ℕ} (hi : i ≤ n) : B.NestedAt (n - i) ((fc c)^[i] y) := by
  have hyn : y ∈ B.domain n := B.domain_succ_subset _ hy
  have e1 : B.piece (n - i + 1) ((fc c)^[i] y) = (fc c)^[i] '' B.piece (n + 1) y := by
    rw [B.image_piece_iterate_le (by omega) hy, show n + 1 - i = n - i + 1 by omega]
  have e2 : B.piece (n - i) ((fc c)^[i] y) = (fc c)^[i] '' B.piece n y :=
    (B.image_piece_iterate_le hi hyn).symm
  unfold NestedAt
  rw [e1, e2]
  exact ((isClosedMap_iterate_fc c i).closure_image_subset _).trans (image_mono hn)

end PuzzleBase

/-- The steps of an orbit without the interior condition: critical (`i ∈ C`, the critical value in
`P_{n+k+2}(f^{i+1} y)`) or univalent (the critical value outside `P_{n+k}(f^{i+1} y)`). -/
def OrbitSteps {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (n N : ℕ) (y : ℂ) (C : Finset ℕ) : Prop :=
  (∀ i k, i + k + 1 = N → i ∈ C → c ∈ (d.toBase h hρ).piece (n + k + 1 + 1) (fc c ((fc c)^[i] y))) ∧
  (∀ i k, i + k + 1 = N → i ∉ C → c ∉ (d.toBase h hρ).piece (n + k) (fc c ((fc c)^[i] y)))

/-- **Transport of the modulus along an orbit, from genuine rings at the start** (stage S3,
conditional route). If the rings of depths `n + N` and `n + N + 1` around `y` are genuine
annuli, then `mod(P_{n+1}(f^N y) ∖ P_{n+2}(f^N y)) ≤ 2^{#C} · mod(P_{n+N+1}(y) ∖ P_{n+N+2}(y))`; no
condition at the intermediate orbit points is needed. -/
theorem puzzle_ring_modulus_orbit_nested {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {n N : ℕ} {y : ℂ}
    (hy : y ∈ (d.toBase h hρ).domain (n + N + 2)) {C : Finset ℕ} (hC : C ⊆ Finset.range N)
    (hO : OrbitSteps h d hρ n N y C) (hn0 : (d.toBase h hρ).NestedAt (n + N) y)
    (hn1 : (d.toBase h hρ).NestedAt (n + N + 1) y) :
    (d.toBase h hρ).ringMod (n + 1) ((fc c)^[N] y) ≤
      2 ^ C.card * (d.toBase h hρ).ringMod (n + N + 1) y := by
  set B := d.toBase h hρ with hB
  have hy1 : y ∈ B.domain (n + N + 1) := B.domain_succ_subset _ hy
  have hy2 : y ∈ B.domain (n + N + 1 + 1) := hy
  set a : ℕ → ℝ≥0∞ := fun j => B.ringMod (n + (N - j) + 1) ((fc c)^[j] y) with ha
  set w : ℕ → ℝ≥0∞ := fun j => if j ∈ C then 2 else 1 with hw
  have hstep : ∀ j < N, a (j + 1) ≤ w j * a j := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, j + k + 1 = N := ⟨N - j - 1, by omega⟩
    have e1 : N - (j + 1) = k := by omega
    have e2 : N - j = k + 1 := by omega
    simp only [ha, hw, e1, e2, Function.iterate_succ_apply' (fc c) j y]
    have hx : (fc c)^[j] y ∈ B.domain (n + k + 1 + 2) :=
      PuzzleBase.iterate_mem_domain (by rwa [show n + k + 1 + 2 + j = n + N + 2 by omega])
    -- the genuine rings at the two orbit points of the step
    have hdown : B.NestedAt (n + k + 1) (fc c ((fc c)^[j] y)) := by
      have := hn1.iterate hy2 (i := j + 1) (by omega)
      rwa [show n + N + 1 - (j + 1) = n + k + 1 by omega, Function.iterate_succ_apply'] at this
    have hup : B.NestedAt (n + k + 1) ((fc c)^[j] y) := by
      have := hn0.iterate hy1 (i := j) (by omega)
      rwa [show n + N - j = n + k + 1 by omega] at this
    by_cases hjC : j ∈ C
    · rw [if_pos hjC]
      exact B.ringMod_le_two_mul hx (hO.1 j k hk hjC) hdown
    · rw [if_neg hjC, one_mul]
      have hx' : (fc c)^[j] y ∈ B.domain (n + k + 3) := hx
      have hx1 : (fc c)^[j] y ∈ B.domain (n + k + 1) :=
        B.domain_succ_subset _ (B.domain_succ_subset _ hx')
      exact B.ringMod_le_of_injOn hx' (puzzle_piece_injOn h hc d hρ (n + k) hx1 (hO.2 j k hk hjC))
        hup hdown
  have hchain := chain_le hstep
  have hprod : ∏ j ∈ Finset.range N, w j = 2 ^ C.card := by
    simp only [hw]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hC]
  rw [hprod] at hchain
  simpa [ha, Nat.add_comm] using hchain

/-- **A child has at least half the modulus of its parent, from genuine rings** (stage S5): the
statement of `puzzle_ring_modulus_child` with the genuineness of the rings of depths `n + N` and
`n + N + 1` around `0` in place of the interior condition at all orbit points. -/
theorem puzzle_ring_modulus_child_nested {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {n N : ℕ} (hN : 1 ≤ N)
    (h0 : (0 : ℂ) ∈ (d.toBase h hρ).domain (n + N + 2))
    (hn0 : (d.toBase h hρ).NestedAt (n + N) 0) (hn1 : (d.toBase h hρ).NestedAt (n + N + 1) 0)
    (hret : (fc c)^[N] 0 ∈ (d.toBase h hρ).piece (n + 2) 0)
    (huni : ∀ i, 0 < i → i < N → (fc c)^[i] 0 ∉ (d.toBase h hρ).piece (n + N - i) 0) :
    (d.toBase h hρ).ringMod (n + 1) 0 ≤ 2 * (d.toBase h hρ).ringMod (n + N + 1) 0 := by
  set B := d.toBase h hρ with hB
  have hO : OrbitSteps h d hρ n N 0 {0} := by
    refine ⟨fun i k hik hi => ?_, fun i k hik hi => ?_⟩
    · have hi0 : i = 0 := by simpa using hi
      subst hi0
      have hcN : c ∈ B.domain (n + N + 1) := by
        rw [PuzzleBase.domain_succ] at h0
        simpa [fc] using h0
      have hk : n + k + 1 + 1 = n + N + 1 := by omega
      have : fc c ((fc c)^[0] 0) = c := by simp [fc]
      rw [this, hk]
      exact B.mem_piece_self hcN
    · have hi0 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · exact absurd (by simp [h]) hi
        · exact h
      intro hcrit
      have := (B.critical_value_mem_piece_iff).1 hcrit
      have hk : n + k + 1 = n + N - i := by omega
      rw [hk] at this
      exact huni i hi0 (by omega) this
  have hC : ({0} : Finset ℕ) ⊆ Finset.range N := by
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    simp [hi0]
    omega
  have horb := puzzle_ring_modulus_orbit_nested h hc d hρ h0 hC hO hn0 hn1
  have hdomN : (fc c)^[N] 0 ∈ B.domain (n + 2) := B.piece_subset_domain _ _ hret
  have hdom0 : (0 : ℂ) ∈ B.domain (n + 2) := B.mem_domain_of_mem_piece hret
  have hcong : B.ringMod (n + 1) ((fc c)^[N] 0) = B.ringMod (n + 1) 0 :=
    B.ringMod_congr hdomN hdom0 (B.piece_eq_of_mem hret)
  rw [hcong, Finset.card_singleton, pow_one] at horb
  exact horb

/-- **A strict child has at least half the modulus of its parent, from genuine rings.** -/
theorem puzzle_ring_modulus_strict_child_nested {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N) {sd : ℕ → ℕ}
    (hsd : ∀ j, 1 ≤ j → ∀ n, (fc c)^[j] 0 ∈ (d.toBase h hρ).piece n 0 ↔ n < sd j) {p N : ℕ}
    (hp : 1 ≤ p) (hS : Tableau.Strict sd p N)
    (hn0 : (d.toBase h hρ).NestedAt (p + N - 1) 0) (hn1 : (d.toBase h hρ).NestedAt (p + N) 0) :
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
  rw [show n + 1 + N - 1 = n + N by omega] at hn0
  rw [show n + 1 + N = n + N + 1 by omega] at hn1 ⊢
  exact puzzle_ring_modulus_child_nested h hc d hρ hN (hy _) hn0 hn1 hret huni

/-- **The pieces around the critical point shrink when the critical orbit is recurrent and the
critical rings are genuine from some depth on** (stage S5, the interior condition removed). Over a
ray datum `d`, with `0` in every domain, no point `z_j`, `j ≥ 1`, of the critical orbit in all the
pieces `P_n(0)`, a recurrent critical orbit, and `closure P_{n+1}(0) ⊆ P_n(0)` for all `n ≥ N₀`:
every connected subset of `⋂ P_n(0)` has at most one point. -/
theorem puzzle_shrinks_of_recurrent_nested {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (d.toBase h hρ).piece n 0)
    (hrecur : ∀ n X, ∃ j, X ≤ j ∧ (fc c)^[j] 0 ∈ (d.toBase h hρ).piece n 0)
    {N₀ : ℕ} (hnest : ∀ n, N₀ ≤ n → (d.toBase h hρ).NestedAt n 0)
    {E : Set ℂ} (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j 0) :
    E.Subsingleton := by
  set B := d.toBase h hρ with hB
  obtain ⟨sd, hsd⟩ := exists_semiCritDepth h d hρ hy hfin
  obtain ⟨hT, hA⟩ := tableau_rules_of_puzzle h hc d hρ hsd
  have hrec : ∀ Bd X : ℕ, ∃ j, X ≤ j ∧ Bd ≤ sd j := by
    intro Bd X
    obtain ⟨j, hj, hjm⟩ := hrecur Bd (max X 1)
    refine ⟨j, le_trans (le_max_left _ _) hj, ?_⟩
    have := (hsd j (le_trans (le_max_right _ _) hj) Bd).1 hjm
    omega
  -- the moduli from the depth `N₀ + 1` on
  set L := N₀ + 1 with hL
  set m : ℕ → ℝ≥0∞ := fun j => if L ≤ j then B.ringMod j 0 else 0 with hm
  have hdiv : ∑' j, m j = ⊤ := by
    refine Tableau.tableau_tsum_modulus_top_from hT hA hrec L (fun p N hpL hp hS => ?_)
      (fun j hj => ?_)
    · have hN := hS.1
      simp only [hm, if_pos hpL, if_pos (show L ≤ p + N by omega)]
      exact puzzle_ring_modulus_strict_child_nested h hc d hρ hy hsd hp hS
        (hnest _ (by omega)) (hnest _ (by omega))
    · simp only [hm, if_pos hj]
      exact (B.ringMod_pos (hnest j (by omega))).ne'
  -- the tail of the nest from the depth `L` on
  have htail : ∑' j, B.ringMod (j + L) 0 = ⊤ := by
    have hinj : Function.Injective fun j : ℕ => j + L := fun a b hab => by simpa using hab
    have hsupp : Function.support m ⊆ Set.range fun j : ℕ => j + L := by
      intro b hb
      have hbL : L ≤ b := by
        by_contra hlt
        exact hb (by simp only [hm, if_neg hlt])
      exact ⟨b - L, by simp only; omega⟩
    rw [← hdiv, ← hinj.tsum_eq hsupp]
    refine tsum_congr fun j => ?_
    simp only [hm, if_pos (show L ≤ j + L by omega)]
  refine MLC.Foundations.Qc.subsingleton_of_tsum_ring_eq_top (P := fun j => B.piece (j + L) 0)
    (fun j => B.isOpen_piece _ _) (fun j => ?_) ?_ ?_ hE (fun j => hEP _)
  · have h1 := hnest (j + L) (by omega)
    have e : j + 1 + L = j + L + 1 := by omega
    show closure (B.piece (j + 1 + L) 0) ⊆ B.piece (j + L) 0
    rw [e]
    exact h1
  · exact (B.isBounded_closure_piece_zero 0).subset
      (closure_mono (B.piece_anti (Nat.zero_le _) (hy _)))
  · rw [← htail]
    refine tsum_congr fun j => ?_
    have e : j + 1 + L = j + L + 1 := by omega
    show _ = MLC.Research.extLength MeasureTheory.volume (MLC.Foundations.Qc.joinFamilyMeasures
      (closure (B.piece (j + L) 0) \ B.piece (j + L + 1) 0)
      (frontier (B.piece (j + L + 1) 0)) (frontier (B.piece (j + L) 0)))
    dsimp only
    rw [e]

end

end MLC.Quadratic
