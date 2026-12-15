import Mlc.Foundations.FDynPuzzleShrink

/-!
# Rings between pieces of arbitrary depths

The rings `P_n(y) ∖ P_{n+1}(y)` of the previous bricks are the case `b = a + 1` of the ring
`closure P_a(y) ∖ P_b(y)` between the pieces of depths `a ≤ b`. The Yoccoz argument works with a
*subsequence* of depths (the levels of the principal nest), so the two modulus inequalities and
the shrinking criterion are needed in this generality:

* `ringModAB_le_two_mul`: if the critical value lies in the inner piece `P_b(f x)`, then
  `mod_{a,b}(f x) ≤ 2 · mod_{a+1,b+1}(x)`;
* `ringModAB_le_of_injOn`: if `f` is injective on `P_a(x)`, then
  `mod_{a,b}(f x) ≤ mod_{a+1,b+1}(x)`;
* `puzzle_shrinks_of_divergent_subnest`: if the moduli of the rings between the pieces of a strictly
  increasing sequence of depths add up to `+∞`, no connected subset of `⋂ P_j(y)` has two points.

The gap between the two hypotheses is the situation in which the critical value lies in the ring
itself, `c ∈ P_a(f x) ∖ P_b(f x)`; the first-return structure of the principal nest is what
avoids it.
-/

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- The ring of the puzzle between `P_a(y)` and `P_b(y)`. -/
def ringAB (a b : ℕ) (y : ℂ) : Set ℂ := closure (B.piece a y) \ B.piece b y

/-- **The modulus of the ring between depths `a` and `b`**: the extremal length of the curves of the
ring joining `∂P_b(y)` to `∂P_a(y)`. -/
def ringModAB (a b : ℕ) (y : ℂ) : ℝ≥0∞ :=
  MLC.Research.extLength volume (MLC.Foundations.Qc.joinFamilyMeasures (B.ringAB a b y)
    (frontier (B.piece b y)) (frontier (B.piece a y)))

/-- The ring of consecutive depths. -/
lemma ringModAB_succ (n : ℕ) (y : ℂ) : B.ringModAB n (n + 1) y = B.ringMod n y := rfl

/-- **Halving of the modulus of the ring between depths `a` and `b`** (critical case). If the
critical value lies in `P_b(f x)` and `closure P_b(f x) ⊆ P_a(f x)`, then
`mod_{a,b}(f x) ≤ 2 · mod_{a+1,b+1}(x)`. -/
theorem ringModAB_le_two_mul {a b : ℕ} (hab : a ≤ b) {x : ℂ} (hx : x ∈ B.domain (b + 1))
    (hcrit : c ∈ B.piece b (fc c x))
    (hnest : closure (B.piece b (fc c x)) ⊆ B.piece a (fc c x)) :
    B.ringModAB a b (fc c x) ≤ 2 * B.ringModAB (a + 1) (b + 1) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hxa : x ∈ B.domain (a + 1) := B.mem_domain_of_le (by omega) hx
  have hfx : fc c x ∈ B.domain (a + k) := by rw [domain_succ] at hx; exact hx
  have hcrit' : c ∈ B.piece a (fc c x) := B.piece_add_subset a hfx hcrit
  have e1 : B.piece (a + 1) x = fc c ⁻¹' B.piece a (fc c x) := B.piece_succ_eq_preimage hxa hcrit'
  have e2 : B.piece (a + k + 1) x = fc c ⁻¹' B.piece (a + k) (fc c x) :=
    B.piece_succ_eq_preimage hx hcrit
  refine extLength_join_le_of_image (U := univ) (d := 2) isOpen_univ
    (differentiable_fc c).differentiableOn (differentiable_fc c).continuous.measurable
    (subset_univ _) ?_ (by norm_num) (fun w => by simpa using encard_fc_fibre_le c w) ?_ ?_ ?_
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    have h1 := B.frontier_image_subset hx ⟨p, hp, rfl⟩
    have h2 := B.frontier_image_subset hxa ⟨q, hq, rfl⟩
    rw [hpq] at h2
    have := hnest (frontier_subset_closure h1)
    rw [(B.isOpen_piece a (fc c x)).frontier_eq] at h2
    exact h2.2 this
  · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    refine ⟨?_, fun hfq => hq2 ?_⟩
    · exact B.closure_image_subset hxa ⟨q, hq1, rfl⟩
    · rw [e2]; exact hfq
  · exact B.frontier_image_subset hx
  · exact B.frontier_image_subset hxa

/-- **Pull-back along a univalent branch does not decrease the modulus of the ring between depths
`a` and `b`.** If `f` is injective on `P_a(x)`, `closure P_{a+1}(x) ⊆ P_a(x)` and
`closure P_b(f x) ⊆ P_a(f x)`, then `mod_{a,b}(f x) ≤ mod_{a+1,b+1}(x)`. -/
theorem ringModAB_le_of_injOn {a b : ℕ} (hab : a ≤ b) {x : ℂ} (hx : x ∈ B.domain (b + 1))
    (hinj : Set.InjOn (fc c) (B.piece a x))
    (hnestUp : closure (B.piece (a + 1) x) ⊆ B.piece a x)
    (hnestDown : closure (B.piece b (fc c x)) ⊆ B.piece a (fc c x)) :
    B.ringModAB a b (fc c x) ≤ B.ringModAB (a + 1) (b + 1) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hxa : x ∈ B.domain (a + 1) := B.mem_domain_of_le (by omega) hx
  have hmono : B.piece (a + k + 1) x ⊆ B.piece a x := by
    have := B.piece_add_subset a (k := k + 1) (z := x) (by simpa [add_assoc] using hx)
    simpa [add_assoc] using this
  have := extLength_join_le_of_image (U := B.piece a x) (d := 1) (f := fc c)
    (G := B.ringAB (a + 1) (a + k + 1) x) (E := frontier (B.piece (a + k + 1) x))
    (F := frontier (B.piece (a + 1) x)) (G' := B.ringAB a (a + k) (fc c x))
    (E' := frontier (B.piece (a + k) (fc c x))) (F' := frontier (B.piece a (fc c x)))
    (B.isOpen_piece _ _) (differentiable_fc c).differentiableOn
    (differentiable_fc c).continuous.measurable
    (fun q hq => hnestUp hq.1) ?_ one_pos ?_ ?_ (B.frontier_image_subset hx)
    (B.frontier_image_subset hxa)
  · simpa [ringModAB] using this
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    have h1 := B.frontier_image_subset hx ⟨p, hp, rfl⟩
    have h2 := B.frontier_image_subset hxa ⟨q, hq, rfl⟩
    rw [hpq] at h2
    have := hnestDown (frontier_subset_closure h1)
    rw [(B.isOpen_piece a (fc c x)).frontier_eq] at h2
    exact h2.2 this
  · intro w
    rw [Nat.cast_one, Set.encard_le_one_iff]
    rintro p q ⟨hp, rfl⟩ ⟨hq, hpq⟩
    exact (hinj hq hp hpq).symm
  · rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    refine ⟨B.closure_image_subset hxa ⟨q, hq1, rfl⟩, fun hfq => hq2 ?_⟩
    rw [← B.image_piece_succ hx] at hfq
    obtain ⟨q', hq', hq'q⟩ := hfq
    have hqU : q ∈ B.piece a x := hnestUp hq1
    have hq'U : q' ∈ B.piece a x := hmono hq'
    rw [hinj hq'U hqU hq'q] at hq'
    exact hq'

/-- The pieces of a strictly increasing sequence of depths are compactly nested, as soon as the
closures of the depth-`1` pieces around the orbit points miss the rays. -/
lemma closure_piece_subnest {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ) {y : ℂ}
    (hy : ∀ N, y ∈ B.domain N) (hint : ∀ j, closure (B.piece 1 ((fc c)^[j] y)) ∩ B.Γ = ∅)
    (j : ℕ) : closure (B.piece (ℓ (j + 1)) y) ⊆ B.piece (ℓ j) y := by
  have hlt : ℓ j < ℓ (j + 1) := hℓ (Nat.lt_succ_self j)
  obtain ⟨t, ht⟩ : ∃ t, ℓ (j + 1) = t + 1 := ⟨ℓ (j + 1) - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, t = ℓ j + k := ⟨t - ℓ j, by omega⟩
  rw [ht]
  refine (B.closure_piece_succ_subset (hy (t + 1)) (hint t)).trans ?_
  rw [hk]
  exact B.piece_add_subset _ (hy _)

end PuzzleBase

/-- **The moduli of the rings of a subnest add up** (superadditivity): for a strictly increasing
sequence of depths, the moduli of the rings between consecutive depths add up to at most the
modulus of the total ring. -/
theorem puzzle_ringModAB_sum_le {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ)
    {ρ : ℝ} (hρ : 0 < ρ) {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ) {y : ℂ}
    (hy : ∀ N, y ∈ (d.toBase h hρ).domain N)
    (hint : ∀ j, closure ((d.toBase h hρ).piece 1 ((fc c)^[j] y)) ∩ d.Γ = ∅) (N : ℕ) :
    ∑ j ∈ Finset.range N, (d.toBase h hρ).ringModAB (ℓ j) (ℓ (j + 1)) y ≤
      (d.toBase h hρ).ringModAB (ℓ 0) (ℓ N) y := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hnest := fun j => (d.toBase h hρ).closure_piece_subnest hℓ hy hint j
  exact MLC.Foundations.Qc.extLength_ring_sum_le (P := fun j => (d.toBase h hρ).piece (ℓ j) y)
    (N := N) (fun _ _ => (d.toBase h hρ).isOpen_piece _ _) (fun j _ => hnest j)

/-- **Divergent moduli of a subnest shrink the pieces** (stage S3, conditional route; the form of
the shrinking criterion for the principal nest of Yoccoz). Over a ray datum `d`: if `y` lies in
every domain, the closures of the depth-`1` pieces around the orbit points miss the rays, and for a
strictly increasing sequence of depths `ℓ` the moduli of the rings
`P_{ℓ j}(y) ∖ P_{ℓ (j+1)}(y)` have divergent sum, then every connected subset of `⋂ P_j(y)` has at
most one point. -/
theorem puzzle_shrinks_of_divergent_subnest {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ) {y : ℂ}
    (hy : ∀ N, y ∈ (d.toBase h hρ).domain N)
    (hint : ∀ j, closure ((d.toBase h hρ).piece 1 ((fc c)^[j] y)) ∩ d.Γ = ∅)
    (hdiv : ∑' j, (d.toBase h hρ).ringModAB (ℓ j) (ℓ (j + 1)) y = ⊤) {E : Set ℂ}
    (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j y) : E.Subsingleton :=
  MLC.Foundations.Qc.subsingleton_of_tsum_ring_eq_top (P := fun j => (d.toBase h hρ).piece (ℓ j) y)
    (fun _ => (d.toBase h hρ).isOpen_piece _ _)
    (fun j => (d.toBase h hρ).closure_piece_subnest hℓ hy hint j)
    ((d.toBase h hρ).isBounded_piece (ℓ 0) y).closure hdiv hE (fun _ => hEP _)

end

end MLC.Quadratic
