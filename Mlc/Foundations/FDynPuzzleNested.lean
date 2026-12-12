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

and conversely a genuine ring around `f^N y` pulls back to one around `y` (`NestedAt.of_iterate`).
So the ring of depth `n` around `0` is genuine exactly when the ring of depth `0` around `z_n` is.

`puzzle_shrinks_of_recurrent_nested` assumes all critical rings genuine from a depth `N₀` on. That
hypothesis is never met by a recurrent orbit: the closure of `P_1(0)` contains `±α` (it is
symmetric and maps onto the closure of a sector at `α`), so the ring of depth `0` around every
point of `P_1(0)` is degenerate, and a recurrent orbit visits `P_1(0)` infinitely often. The form
used by Yoccoz is one genuine ring, propagated along the tableau: a *good* depth (two consecutive
genuine critical rings) passes to its strict children (`goodDepth_strict_child`), the halving
counts the tree of good depths (`Tableau.tableau_tsum_modulus_top_good`), and the degenerate rings
are discarded by a gapped subsequence (`puzzle_shrinks_of_good_divergent`). The result,
`puzzle_shrinks_of_recurrent_root`, assumes a single good depth beyond the critical value.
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

/-- **A genuine ring is pulled back to a genuine ring.** If the ring of depth `p` around `f^N y` is a
genuine annulus, so is the ring of depth `p + N` around `y`: the closure of `P_{p+N+1}(y)` is a
connected set through `y` that `f^N` maps into `closure P_{p+1}(f^N y) ⊆ P_p(f^N y)`. -/
lemma NestedAt.of_iterate {B : PuzzleBase c} {p N : ℕ} {y : ℂ} (hy : y ∈ B.domain (p + N + 1))
    (hn : B.NestedAt p ((fc c)^[N] y)) : B.NestedAt (p + N) y := by
  unfold NestedAt at hn ⊢
  have himg : (fc c)^[N] '' B.piece (p + N + 1) y = B.piece (p + 1) ((fc c)^[N] y) := by
    rw [B.image_piece_iterate_le (by omega) hy, show p + N + 1 - N = p + 1 by omega]
  have hsub : closure (B.piece (p + N + 1) y) ⊆ (fc c)^[N] ⁻¹' B.piece p ((fc c)^[N] y) := by
    intro z hz
    have : (fc c)^[N] z ∈ closure ((fc c)^[N] '' B.piece (p + N + 1) y) :=
      image_closure_subset_closure_image (continuous_iterate_fc c N) ⟨z, hz, rfl⟩
    rw [himg] at this
    exact hn this
  have hdom : (fc c)^[N] ⁻¹' B.piece p ((fc c)^[N] y) ⊆ B.domain (p + N) := by
    intro z hz
    have := B.piece_subset_domain _ _ hz
    simp only [PuzzleBase.domain, Set.mem_preimage] at this ⊢
    rwa [Function.iterate_add_apply]
  have hy0 : y ∈ closure (B.piece (p + N + 1) y) := subset_closure (B.mem_piece_self hy)
  exact (isPreconnected_connectedComponentIn (F := B.domain (p + N + 1)) (x := y)).closure
    |>.subset_connectedComponentIn hy0 (hsub.trans hdom)

/-- The genuineness of a ring depends only on the pieces: it is the same around two points of the
inner piece. -/
lemma NestedAt.congr {B : PuzzleBase c} {p : ℕ} {x y : ℂ} (hx : x ∈ B.piece (p + 1) y)
    (hy : y ∈ B.domain (p + 1)) (hn : B.NestedAt p y) : B.NestedAt p x := by
  have hx0 : x ∈ B.piece p y := B.piece_succ_subset hy hx
  unfold NestedAt at hn ⊢
  rw [B.piece_eq_of_mem hx, B.piece_eq_of_mem hx0]
  exact hn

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
every connected subset of `⋂ P_n(0)` has at most one point. The hypothesis `hnest` is never met
when the critical orbit is recurrent (see the module docstring); `puzzle_shrinks_of_recurrent_root`
is the usable form. -/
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

/-- A *good* depth `q` for the critical nest: `q ≥ 1` and the rings of depths `q − 1` and `q` around
`0` are genuine annuli. -/
def GoodDepth {c : ℂ} (B : PuzzleBase c) (q : ℕ) : Prop :=
  1 ≤ q ∧ B.NestedAt (q - 1) 0 ∧ B.NestedAt q 0

/-- **Good depths are inherited by strict children**: a strict child `p + N` of `p` comes from a
return `f^N 0 ∈ P_{p+1}(0)`, and the two genuine rings around `0` at depths `p − 1`, `p` are the
rings around `f^N 0`, which pull back to the rings of depths `p + N − 1`, `p + N` around `0`. -/
lemma goodDepth_strict_child {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ}
    (hρ : 0 < ρ) (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N) {sd : ℕ → ℕ}
    (hsd : ∀ j, 1 ≤ j → ∀ n, (fc c)^[j] 0 ∈ (d.toBase h hρ).piece n 0 ↔ n < sd j) {p N : ℕ}
    (hG : GoodDepth (d.toBase h hρ) p) (hS : Tableau.Strict sd p N) :
    GoodDepth (d.toBase h hρ) (p + N) := by
  set B := d.toBase h hρ with hB
  obtain ⟨hp, hn0, hn1⟩ := hG
  obtain ⟨hN, hNH, -⟩ := hS
  have hret : (fc c)^[N] 0 ∈ B.piece (p + 1) 0 := (hsd N hN (p + 1)).2 (by omega)
  have hret' : (fc c)^[N] 0 ∈ B.piece (p - 1 + 1) 0 := by
    rw [show p - 1 + 1 = p by omega]
    exact B.piece_succ_subset (hy _) hret
  refine ⟨by omega, ?_, ?_⟩
  · have := PuzzleBase.NestedAt.of_iterate (hy (p - 1 + N + 1)) (hn0.congr hret' (hy _))
    rwa [show p - 1 + N = p + N - 1 by omega] at this
  · exact PuzzleBase.NestedAt.of_iterate (hy _) (hn1.congr hret (hy _))

/-- **Divergent moduli over gapped genuine depths shrink the pieces.** If `ℓ` is a sequence of
good depths with gaps at least `2`, and the moduli of the rings at the depths `ℓ j` have divergent
sum, then every connected subset of `⋂ P_j(0)` has at most one point. The pieces
`P_{ℓ 0} ⊇ P_{ℓ 0 + 1} ⊇ P_{ℓ 1} ⊇ P_{ℓ 1 + 1} ⊇ …` are compactly nested: the second inclusion
because the ring of depth `ℓ (j+1) − 1` is genuine. -/
theorem puzzle_shrinks_of_gapped_good {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N)
    {ℓ : ℕ → ℕ} (hgap : ∀ j, ℓ j + 2 ≤ ℓ (j + 1)) (hgood : ∀ j, GoodDepth (d.toBase h hρ) (ℓ j))
    (hdiv : ∑' j, (d.toBase h hρ).ringMod (ℓ j) 0 = ⊤) {E : Set ℂ} (hE : IsPreconnected E)
    (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j 0) : E.Subsingleton := by
  set B := d.toBase h hρ with hB
  set Q : ℕ → Set ℂ := fun k => B.piece (ℓ (k / 2) + k % 2) 0 with hQ
  have hQe : ∀ j, Q (2 * j) = B.piece (ℓ j) 0 := fun j => by
    simp only [hQ, show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega, add_zero]
  have hQo : ∀ j, Q (2 * j + 1) = B.piece (ℓ j + 1) 0 := fun j => by
    simp only [hQ, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]
  have hnest : ∀ k, closure (Q (k + 1)) ⊆ Q k := by
    intro k
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [hQo, hQe]
      exact (hgood j).2.2
    · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, hQe, hQo]
      have h1 := (hgood (j + 1)).2.1
      have h2 := (hgood (j + 1)).1
      unfold PuzzleBase.NestedAt at h1
      rw [show ℓ (j + 1) - 1 + 1 = ℓ (j + 1) by omega] at h1
      exact h1.trans (B.piece_anti (by have := hgap j; omega) (hy _))
  set F : ℕ → ℝ≥0∞ := fun k => MLC.Research.extLength MeasureTheory.volume
    (MLC.Foundations.Qc.joinFamilyMeasures (closure (Q k) \ Q (k + 1)) (frontier (Q (k + 1)))
      (frontier (Q k))) with hF
  have hFe : ∀ j, F (2 * j) = B.ringMod (ℓ j) 0 := fun j => by
    simp only [hF, hQe, hQo]
    rfl
  have hFtop : ∑' k, F k = ⊤ := by
    refine top_unique (le_trans (le_of_eq hdiv.symm) ?_)
    calc ∑' j, B.ringMod (ℓ j) 0 = ∑' j, F (2 * j) := tsum_congr fun j => (hFe j).symm
      _ ≤ ∑' k, F k := ENNReal.tsum_comp_le_tsum_of_injective
          (fun a b hab => by simpa using hab) F
  refine MLC.Foundations.Qc.subsingleton_of_tsum_ring_eq_top (P := Q)
    (fun k => B.isOpen_piece _ _) hnest ?_ hFtop hE (fun k => hEP _)
  exact (B.isBounded_closure_piece_zero 0).subset
    (closure_mono (B.piece_anti (Nat.zero_le _) (hy _)))

/-- **Divergent moduli at good depths shrink the pieces.** With the degenerate rings counted as
`0`, if the moduli of the rings at the good depths have divergent sum, every connected subset of
`⋂ P_j(0)` has at most one point. One of the two parity classes of good depths carries a divergent
sum; it is infinite because each ring around a nontrivial continuum has a finite modulus, and its
enumeration has gaps at least `2`. -/
theorem puzzle_shrinks_of_good_divergent {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N)
    [DecidablePred (GoodDepth (d.toBase h hρ))]
    (hdiv : ∑' j, (if GoodDepth (d.toBase h hρ) j then (d.toBase h hρ).ringMod j 0 else 0) = ⊤)
    {E : Set ℂ} (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j 0) :
    E.Subsingleton := by
  set m : ℕ → ℝ≥0∞ := fun j => if GoodDepth (d.toBase h hρ) j then (d.toBase h hρ).ringMod j 0
    else 0 with hm
  intro a ha b hb
  by_contra hne
  -- each genuine ring around the continuum has a finite modulus
  have hfin : ∀ j, GoodDepth (d.toBase h hρ) j → (d.toBase h hρ).ringMod j 0 ≠ ⊤ := by
    intro j hj
    have hD : 0 < dist b a := dist_pos.2 (Ne.symm hne)
    obtain ⟨r, hr⟩ := ((d.toBase h hρ).isBounded_closure_piece_zero 0).subset_ball a
    have hcl : closure ((d.toBase h hρ).piece j 0) ⊆ Metric.ball a (max r (dist b a + 1)) :=
      (closure_mono ((d.toBase h hρ).piece_anti (Nat.zero_le _) (hy _))).trans
        (hr.trans (Metric.ball_subset_ball (le_max_left _ _)))
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (MLC.Foundations.Qc.extLength_join_le_of_continuum ((d.toBase h hρ).isOpen_piece _ _) ((d.toBase h hρ).isOpen_piece _ _)
        hj.2.2 hcl hE (hEP _) ha hb hD le_rfl (lt_max_of_lt_right (by linarith)))
  -- a parity class with a divergent sum
  have hsplit := tsum_even_add_odd (f := m) ENNReal.summable ENNReal.summable
  have hdiv' : ∑' j, m j = ⊤ := hdiv
  rw [← hsplit, ENNReal.add_eq_top] at hdiv'
  replace hsplit := hdiv'
  have key : ∀ i : ℕ, ∑' k, m (2 * k + i) = ⊤ → False := by
    intro i hi
    set s : Set ℕ := {k | GoodDepth (d.toBase h hρ) (2 * k + i)} with hs
    by_cases hsf : s.Finite
    · have hlt : ∑' k, m (2 * k + i) ≠ ⊤ := by
        rw [tsum_eq_sum (s := hsf.toFinset) (fun k hk => by
          simp only [Set.Finite.mem_toFinset, hs, Set.mem_setOf_eq] at hk
          simp only [hm, if_neg hk])]
        refine ENNReal.sum_ne_top.2 fun k hk => ?_
        simp only [Set.Finite.mem_toFinset, hs, Set.mem_setOf_eq] at hk
        simp only [hm, if_pos hk]
        exact hfin _ hk
      exact hlt hi
    · haveI : Infinite s := (show s.Infinite from hsf).to_subtype
      set e := Nat.Subtype.orderIsoOfNat s with he
      set ℓ : ℕ → ℕ := fun j => 2 * (e j : ℕ) + i with hℓ
      have hgap : ∀ j, ℓ j + 2 ≤ ℓ (j + 1) := fun j => by
        have h' : (e j : ℕ) < e (j + 1) := e.strictMono (show j < j + 1 by omega)
        simp only [hℓ]
        omega
      have hgood : ∀ j, GoodDepth (d.toBase h hρ) (ℓ j) := fun j => (e j).2
      have hdivℓ : ∑' j, (d.toBase h hρ).ringMod (ℓ j) 0 = ⊤ := by
        rw [← hi]
        have h1 : ∑' j, (d.toBase h hρ).ringMod (ℓ j) 0 = ∑' x : s, m (2 * (x : ℕ) + i) := by
          rw [← e.toEquiv.tsum_eq]
          refine tsum_congr fun j => ?_
          simp only [hm, OrderIso.coe_toEquiv]
          rw [if_pos (hgood j)]
        rw [h1]
        refine tsum_subtype_eq_of_support_subset (f := fun k => m (2 * k + i)) (s := s)
          fun k hk => ?_
        by_contra hks
        exact hk (by simp only [hm]; exact if_neg hks)
      exact hne (puzzle_shrinks_of_gapped_good h d hρ hy hgap hgood hdivℓ hE hEP ha hb)
  rcases hsplit with h0 | h1
  · exact key 0 (by simpa using h0)
  · exact key 1 h1

/-- **The pieces around the critical point shrink for a recurrent critical orbit with one good
depth beyond the critical value** (stage S5; the hypothesis of Yoccoz's argument, a nondegenerate
critical annulus, in place of the interior condition). Over a ray datum `d`, with `0` in every
domain, no point `z_j`, `j ≥ 1`, of the critical orbit in all the pieces `P_n(0)`, and a recurrent
critical orbit: if for some `r` the critical value is outside `P_r(0)` and the closures of the
depth-`1` pieces around `z_r` and `z_{r+1}` miss the rays, then every connected subset of
`⋂ P_n(0)` has at most one point. -/
theorem puzzle_shrinks_of_recurrent_root {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (d.toBase h hρ).piece n 0)
    (hrecur : ∀ n X, ∃ j, X ≤ j ∧ (fc c)^[j] 0 ∈ (d.toBase h hρ).piece n 0)
    {r : ℕ} (hcr : c ∉ (d.toBase h hρ).piece r 0)
    (hΓ0 : closure ((d.toBase h hρ).piece 1 ((fc c)^[r] 0)) ∩ d.Γ = ∅)
    (hΓ1 : closure ((d.toBase h hρ).piece 1 ((fc c)^[r + 1] 0)) ∩ d.Γ = ∅)
    {E : Set ℂ} (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j 0) :
    E.Subsingleton := by
  classical
  set B := d.toBase h hρ with hB
  obtain ⟨sd, hsd⟩ := exists_semiCritDepth h d hρ hy hfin
  obtain ⟨hT, hA⟩ := tableau_rules_of_puzzle h hc d hρ hsd
  have hrec : ∀ Bd X : ℕ, ∃ j, X ≤ j ∧ Bd ≤ sd j := by
    intro Bd X
    obtain ⟨j, hj, hjm⟩ := hrecur Bd (max X 1)
    refine ⟨j, le_trans (le_max_left _ _) hj, ?_⟩
    have := (hsd j (le_trans (le_max_right _ _) hj) Bd).1 hjm
    omega
  -- the root: the depth `r + 1`
  have hdomr : ∀ k, (fc c)^[k] 0 ∈ B.domain 1 := fun k =>
    PuzzleBase.iterate_mem_domain (by simpa using hy (1 + k))
  have hroot : GoodDepth B (r + 1) := by
    refine ⟨by omega, ?_, ?_⟩
    · have h0 := B.nestedAt_of_interior (n := 0) (by simpa using hdomr r) (by simpa using hΓ0)
      have := PuzzleBase.NestedAt.of_iterate (p := 0) (N := r) (hy _) h0
      simpa using this
    · have h0 := B.nestedAt_of_interior (n := 0) (by simpa using hdomr (r + 1))
        (by simpa using hΓ1)
      have := PuzzleBase.NestedAt.of_iterate (p := 0) (N := r + 1) (hy _) h0
      simpa using this
  have hr1 : sd 1 < r + 1 := by
    have := (hsd 1 le_rfl r).not.1 (by simpa [fc] using hcr)
    omega
  set m : ℕ → ℝ≥0∞ := fun j => if GoodDepth B j then B.ringMod j 0 else 0 with hm
  have hdiv : ∑' j, m j = ⊤ := by
    refine Tableau.tableau_tsum_modulus_top_good hT hA hrec (GoodDepth B)
      (fun p N _ hG hS => goodDepth_strict_child h d hρ hy hsd hG hS)
      (fun p N hp hG hS => ?_) (fun j hj => ?_) hr1 hroot
    · have hG' : GoodDepth B (p + N) := goodDepth_strict_child h d hρ hy hsd hG hS
      simp only [hm, if_pos hG, if_pos hG']
      exact puzzle_ring_modulus_strict_child_nested h hc d hρ hy hsd hp hS hG'.2.1 hG'.2.2
    · simp only [hm, if_pos hj]
      exact (B.ringMod_pos hj.2.2).ne'
  exact puzzle_shrinks_of_good_divergent h d hρ hy hdiv hE hEP

end

end MLC.Quadratic
