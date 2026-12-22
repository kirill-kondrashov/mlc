import Mlc.Foundations.FDynPacman
import Mlc.Foundations.FDynPuzzleRingAB

/-!
# The rings cut at the backward orbit of the rays

For a pinched first return the ring `closure P_a(y) ∖ P_b(y)` is not an annulus: the closure of the
inner piece touches the outer one at points that `f^a` maps into the rays `Γ`, and the modulus of the
ring is `0`. The *cut* ring removes the set `Γ_s = (f^s)⁻¹(Γ)` of the points that `f^s` maps into the
rays. A curve of the cut ring joining the frontiers of the two pieces ends on the equipotential part of
the outer frontier, away from the pinch, so the modulus is positive (`ringModCut_pos`).

* `PuzzleBase.cutSet s`: `Γ_s`; it grows with `s` (`cutSet_mono`) because `Γ` is forward invariant.
* `PuzzleBase.ringModCut s a b y`: the extremal length of the curves of `ringAB a b y ∖ Γ_s` joining
  `∂P_b(y) ∖ Γ_s` to `∂P_a(y) ∖ Γ_s`.
* `ringModCut_le_two_mul`, `ringModCut_le_of_injOn`: the two pull-back inequalities, with **no
  genuineness hypothesis**: the points of `closure P_{a+1}(x) ∖ P_a(x)` lie in `Γ_a`, so they are cut
  away, and the images of the two frontiers lie on different equipotentials.
* `cut_ring_modulus_orbit`: transport along an orbit with the loss of a factor `2` per critical step.
* `pacman_cut_ring_modulus`: for a first return, `mod_cut(P_{n+1}(v) ∖ P_{n+2}(v)) ≤ 2 ·
  mod_cut(P_{n+k+2}(0) ∖ P_{n+k+3}(0))`, with no condition on the rings around `0`.
* `ringModCut_pos`: a cut ring between two depths has a positive modulus.

By hand: the cut ring is the ring of the pacman in the plane cut along the rays; the survey asks for
bounds on such moduli uniform in the relative period. That the cut moduli of the satellite pacmans are
bounded below uniformly is not proved here, and neither is any link to the shrinking of the nest (the cut
modulus is at least the modulus of the ring, so it cannot bound the diameter).
-/

open Complex Filter Topology Set MeasureTheory
open scoped ENNReal

namespace MLC.Quadratic

noncomputable section

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- The points that `f^s` maps into the rays. -/
def cutSet (s : ℕ) : Set ℂ := (fc c)^[s] ⁻¹' B.Γ

lemma isClosed_cutSet (s : ℕ) : IsClosed (B.cutSet s) :=
  B.closed.preimage (continuous_iterate_fc c s)

lemma iterate_mem_Γ (t : ℕ) {w : ℂ} (hw : w ∈ B.Γ) : (fc c)^[t] w ∈ B.Γ := by
  induction t generalizing w with
  | zero => simpa using hw
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih (B.inv _ hw)

lemma cutSet_mono {a s : ℕ} (h : a ≤ s) : B.cutSet a ⊆ B.cutSet s := by
  intro z hz
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  show (fc c)^[a + t] z ∈ B.Γ
  rw [add_comm, Function.iterate_add_apply]
  exact B.iterate_mem_Γ t hz

lemma fc_mem_cutSet_iff {s : ℕ} {z : ℂ} : fc c z ∈ B.cutSet s ↔ z ∈ B.cutSet (s + 1) := by
  show (fc c)^[s] (fc c z) ∈ B.Γ ↔ (fc c)^[s + 1] z ∈ B.Γ
  rw [Function.iterate_succ_apply]

lemma green_fc (z : ℂ) : green_function c (fc c z) = 2 * green_function c z := by
  have := PuzzleBase.green_iterate (c := c) 1 z
  simpa using this

lemma piece_subset_of_le {a b : ℕ} (hab : a ≤ b) {x : ℂ} (hx : x ∈ B.domain b) :
    B.piece b x ⊆ B.piece a x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  exact B.piece_mono hx

/-- The closure of a piece of depth `n` lies in `{G ≤ ρ / 2^n}`. -/
lemma green_le_of_mem_closure_piece {n : ℕ} {y : ℂ} {z : ℂ} (hz : z ∈ closure (B.piece n y)) :
    green_function c z ≤ B.ρ / 2 ^ n := by
  have hsub : B.piece n y ⊆ {w | green_function c w ≤ B.ρ / 2 ^ n} :=
    fun w hw => (B.green_lt_of_mem_domain (B.piece_subset_domain _ _ hw)).le
  exact (isClosed_le (continuous_green_function c) continuous_const).closure_subset_iff.2 hsub hz

/-- **The frontier of a piece lies on the equipotential, or in the cut.** -/
lemma green_eq_of_mem_frontier_piece {a s : ℕ} (hsa : a ≤ s) {y z : ℂ}
    (hz : z ∈ frontier (B.piece a y)) (hzc : z ∉ B.cutSet s) : green_function c z = B.ρ / 2 ^ a := by
  have h1 : z ∈ frontier (B.domain a) :=
    PuzzleBase.frontier_connectedComponentIn_subset (B.isOpen_domain a) y hz
  have h2 : (fc c)^[a] z ∈ frontier B.base0 :=
    (continuous_iterate_fc c a).frontier_preimage_subset _ h1
  rcases B.frontier_base0_subset h2 with h3 | h3
  · have h3' : green_function c ((fc c)^[a] z) = B.ρ := h3
    rw [PuzzleBase.green_iterate] at h3'
    have : (0 : ℝ) < 2 ^ a := by positivity
    field_simp
    linarith
  · exact absurd (B.cutSet_mono hsa h3) hzc

/-- **The pinch lies in the cut**: a point of the closure of a deeper piece that is not in the
shallower one is mapped by `f^m` into the rays. -/
lemma mem_cutSet_of_closure_diff {m d : ℕ} (hd : 0 < d) {x : ℂ} (hx : x ∈ B.domain (m + d)) {z : ℂ}
    (hz : z ∈ closure (B.piece (m + d) x)) (hzU : z ∉ B.piece m x) : z ∈ B.cutSet m := by
  have hsub : B.piece (m + d) x ⊆ B.piece m x := B.piece_mono hx
  have hfr : z ∈ frontier (B.piece m x) := by
    rw [(B.isOpen_piece m x).frontier_eq]
    exact ⟨closure_mono hsub hz, hzU⟩
  have h1 : z ∈ frontier (B.domain m) :=
    PuzzleBase.frontier_connectedComponentIn_subset (B.isOpen_domain m) x hfr
  have h2 : (fc c)^[m] z ∈ frontier B.base0 :=
    (continuous_iterate_fc c m).frontier_preimage_subset _ h1
  rcases B.frontier_base0_subset h2 with h3 | h3
  · exfalso
    have hG := B.green_le_of_mem_closure_piece hz
    have h3' : green_function c ((fc c)^[m] z) = B.ρ := h3
    rw [PuzzleBase.green_iterate] at h3'
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    have h2d : (2 : ℝ) ≤ 2 ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
    have hp : (0 : ℝ) < 2 ^ d := by positivity
    have h4 : (2 : ℝ) ^ m * green_function c z ≤ B.ρ / 2 ^ d := by
      calc (2 : ℝ) ^ m * green_function c z ≤ 2 ^ m * (B.ρ / 2 ^ (m + d)) :=
            mul_le_mul_of_nonneg_left hG h2m.le
        _ = B.ρ / 2 ^ d := by rw [pow_add]; field_simp
    have h5 : B.ρ / 2 ^ d ≤ B.ρ / 2 :=
      div_le_div_of_nonneg_left B.ρ_pos.le (by norm_num) h2d
    linarith [B.ρ_pos]
  · exact h3

/-- A point of the closure of `P_{a+1}(x)` that is not cut at level `a` lies in `P_a(x)`. -/
lemma mem_piece_of_closure_succ {a s : ℕ} (hsa : a ≤ s) {x : ℂ} (hx : x ∈ B.domain (a + 1)) {z : ℂ}
    (hz : z ∈ closure (B.piece (a + 1) x)) (hzc : z ∉ B.cutSet s) : z ∈ B.piece a x := by
  by_contra hzU
  exact hzc (B.cutSet_mono hsa (B.mem_cutSet_of_closure_diff Nat.one_pos hx hz hzU))

/-- The modulus of the ring between depths `a` and `b`, cut at the points that `f^s` maps into the
rays. -/
def ringModCut (s a b : ℕ) (y : ℂ) : ℝ≥0∞ :=
  MLC.Research.extLength volume (MLC.Foundations.Qc.joinFamilyMeasures
    (B.ringAB a b y \ B.cutSet s) (frontier (B.piece b y) \ B.cutSet s)
    (frontier (B.piece a y) \ B.cutSet s))

lemma cut_image_frontier {n s : ℕ} {x : ℂ} (hx : x ∈ B.domain (n + 1)) :
    fc c '' (frontier (B.piece (n + 1) x) \ B.cutSet (s + 1)) ⊆
      frontier (B.piece n (fc c x)) \ B.cutSet s := by
  rintro _ ⟨p, ⟨hp, hpc⟩, rfl⟩
  exact ⟨B.frontier_image_subset hx ⟨p, hp, rfl⟩, fun h => hpc (B.fc_mem_cutSet_iff.1 h)⟩

/-- The images of the two cut frontiers lie on different equipotentials. -/
lemma cut_disjoint {a b s : ℕ} (hab : a < b) (hsa : a ≤ s) {x : ℂ} (_hx : x ∈ B.domain (b + 1)) :
    Disjoint (fc c '' (frontier (B.piece (b + 1) x) \ B.cutSet (s + 1)))
      (fc c '' (frontier (B.piece (a + 1) x) \ B.cutSet (s + 1))) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, ⟨hp, hpc⟩, rfl⟩ ⟨q, ⟨hq, hqc⟩, hpq⟩
  have hGp : green_function c p ≤ B.ρ / 2 ^ (b + 1) :=
    B.green_le_of_mem_closure_piece (frontier_subset_closure hp)
  have hGq : green_function c q = B.ρ / 2 ^ (a + 1) :=
    B.green_eq_of_mem_frontier_piece (by omega) hq hqc
  have h1 : green_function c (fc c q) = green_function c (fc c p) := by rw [hpq]
  rw [green_fc (c := c) q, green_fc (c := c) p] at h1
  have hlt : B.ρ / 2 ^ b < B.ρ / 2 ^ a :=
    div_lt_div_of_pos_left B.ρ_pos (by positivity) (pow_lt_pow_right₀ (by norm_num) hab)
  have e1 : B.ρ / 2 ^ (a + 1) = B.ρ / 2 ^ a / 2 := by rw [pow_succ]; field_simp
  have e2 : B.ρ / 2 ^ (b + 1) = B.ρ / 2 ^ b / 2 := by rw [pow_succ]; field_simp
  rw [e2] at hGp
  rw [e1] at hGq
  linarith

/-- **Halving of the cut modulus** (critical case): if the critical value lies in `P_b(f x)`, then
`mod_cut^s_{a,b}(f x) ≤ 2 · mod_cut^{s+1}_{a+1,b+1}(x)`, with no genuineness hypothesis. -/
theorem ringModCut_le_two_mul {a b s : ℕ} (hab : a < b) (hsa : a ≤ s) {x : ℂ}
    (hx : x ∈ B.domain (b + 1)) (hcrit : c ∈ B.piece b (fc c x)) :
    B.ringModCut s a b (fc c x) ≤ 2 * B.ringModCut (s + 1) (a + 1) (b + 1) x := by
  have hxa : x ∈ B.domain (a + 1) := B.mem_domain_of_le (by omega) hx
  have e2 : B.piece (b + 1) x = fc c ⁻¹' B.piece b (fc c x) := B.piece_succ_eq_preimage hx hcrit
  unfold ringModCut
  refine extLength_join_le_of_image (U := univ) (d := 2) isOpen_univ
    (differentiable_fc c).differentiableOn (differentiable_fc c).continuous.measurable
    (subset_univ _) (B.cut_disjoint hab hsa hx) (by norm_num)
    (fun w => by simpa using encard_fc_fibre_le c w) ?_ (B.cut_image_frontier hx)
    (B.cut_image_frontier hxa)
  rintro _ ⟨q, ⟨⟨hq1, hq2⟩, hq3⟩, rfl⟩
  refine ⟨⟨B.closure_image_subset hxa ⟨q, hq1, rfl⟩, fun hfq => hq2 ?_⟩,
    fun h => hq3 (B.fc_mem_cutSet_iff.1 h)⟩
  rw [e2]; exact hfq

/-- **Pull-back of the cut modulus along a univalent branch**: if `f` is injective on `P_a(x)`, then
`mod_cut^s_{a,b}(f x) ≤ mod_cut^{s+1}_{a+1,b+1}(x)`, with no genuineness hypothesis. -/
theorem ringModCut_le_of_injOn {a b s : ℕ} (hab : a < b) (hsa : a ≤ s) {x : ℂ}
    (hx : x ∈ B.domain (b + 1)) (hinj : Set.InjOn (fc c) (B.piece a x)) :
    B.ringModCut s a b (fc c x) ≤ B.ringModCut (s + 1) (a + 1) (b + 1) x := by
  have hxa : x ∈ B.domain (a + 1) := B.mem_domain_of_le (by omega) hx
  have hmono : B.piece (b + 1) x ⊆ B.piece a x := B.piece_subset_of_le (by omega) hx
  have key := extLength_join_le_of_image (U := B.piece a x) (d := 1) (f := fc c)
    (G := B.ringAB (a + 1) (b + 1) x \ B.cutSet (s + 1))
    (E := frontier (B.piece (b + 1) x) \ B.cutSet (s + 1))
    (F := frontier (B.piece (a + 1) x) \ B.cutSet (s + 1))
    (G' := B.ringAB a b (fc c x) \ B.cutSet s)
    (E' := frontier (B.piece b (fc c x)) \ B.cutSet s)
    (F' := frontier (B.piece a (fc c x)) \ B.cutSet s)
    (B.isOpen_piece _ _) (differentiable_fc c).differentiableOn
    (differentiable_fc c).continuous.measurable
    (fun q hq => B.mem_piece_of_closure_succ (by omega) hxa hq.1.1 hq.2)
    (B.cut_disjoint hab hsa hx) one_pos ?_ ?_ (B.cut_image_frontier hx) (B.cut_image_frontier hxa)
  · simpa [ringModCut] using key
  · intro w
    rw [Nat.cast_one, Set.encard_le_one_iff]
    rintro p q ⟨hp, rfl⟩ ⟨hq, hpq⟩
    exact (hinj hq hp hpq).symm
  · rintro _ ⟨q, ⟨⟨hq1, hq2⟩, hq3⟩, rfl⟩
    have hqU : q ∈ B.piece a x := B.mem_piece_of_closure_succ (by omega) hxa hq1 hq3
    refine ⟨⟨B.closure_image_subset hxa ⟨q, hq1, rfl⟩, fun hfq => hq2 ?_⟩,
      fun h => hq3 (B.fc_mem_cutSet_iff.1 h)⟩
    rw [← B.image_piece_succ hx] at hfq
    obtain ⟨q', hq', hq'q⟩ := hfq
    have hq'U : q' ∈ B.piece a x := hmono hq'
    rw [hinj hq'U hqU hq'q] at hq'
    exact hq'

/-- **A cut ring between two depths has a positive modulus.** -/
theorem ringModCut_pos {a b s : ℕ} (hab : a < b) (hsa : a ≤ s) {y : ℂ} :
    0 < B.ringModCut s a b y := by
  have hbd : Bornology.IsBounded (closure (B.piece a y) ∪ closure (B.piece b y)) :=
    ((B.isBounded_piece a y).closure).union (B.isBounded_piece b y).closure
  have hK : IsCompact (closure (closure (B.piece a y) ∪ closure (B.piece b y))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbd.closure
  have hε : 0 < B.ρ / 2 ^ a - B.ρ / 2 ^ b := by
    have : B.ρ / 2 ^ b < B.ρ / 2 ^ a :=
      div_lt_div_of_pos_left B.ρ_pos (by positivity) (pow_lt_pow_right₀ (by norm_num) hab)
    linarith
  have huc := hK.uniformContinuousOn_of_continuous (continuous_green_function c).continuousOn
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuousOn_iff.1 huc _ hε
  have hsep : ∀ x ∈ frontier (B.piece b y) \ B.cutSet s, ∀ z ∈ frontier (B.piece a y) \ B.cutSet s,
      δ ≤ dist x z := by
    rintro x ⟨hx, -⟩ z ⟨hz, hzc⟩
    by_contra hlt
    rw [not_le] at hlt
    have hxK : x ∈ closure (closure (B.piece a y) ∪ closure (B.piece b y)) :=
      subset_closure (Or.inr (frontier_subset_closure hx))
    have hzK : z ∈ closure (closure (B.piece a y) ∪ closure (B.piece b y)) :=
      subset_closure (Or.inl (frontier_subset_closure hz))
    have h1 := hδG x hxK z hzK hlt
    have hGx : green_function c x ≤ B.ρ / 2 ^ b :=
      B.green_le_of_mem_closure_piece (frontier_subset_closure hx)
    have hGz : green_function c z = B.ρ / 2 ^ a := B.green_eq_of_mem_frontier_piece hsa hz hzc
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.1, h1.2]
  have hGm : MeasurableSet (B.ringAB a b y \ B.cutSet s) :=
    (isClosed_closure.measurableSet.diff (B.isOpen_piece b y).measurableSet).diff
      (B.isClosed_cutSet s).measurableSet
  have hGf : volume (B.ringAB a b y \ B.cutSet s) ≠ ⊤ :=
    ((B.isBounded_piece a y).closure.measure_lt_top.trans_le'
      (measure_mono (sdiff_subset.trans sdiff_subset))).ne
  refine lt_of_lt_of_le ?_ (MLC.Foundations.Qc.le_extLength_joinFamilyMeasures hGm hsep)
  exact ENNReal.div_pos (pow_ne_zero 2 (by simpa using hδ)) hGf

end PuzzleBase

/-- **Transport of the cut modulus along an orbit** (stage S4, Problem 4.3), with no genuineness
hypothesis: `mod_cut^s(P_{n+1}(f^N y) ∖ P_{n+2}(f^N y)) ≤ 2^{#C} · mod_cut^{s+N}(P_{n+N+1}(y) ∖
P_{n+N+2}(y))` for `s ≥ n + 1`. -/
theorem cut_ring_modulus_orbit {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {n N s : ℕ} (hs : n + 1 ≤ s)
    {y : ℂ} (hy : y ∈ (d.toBase h hρ).domain (n + N + 2)) {C : Finset ℕ} (hC : C ⊆ Finset.range N)
    (hO : OrbitSteps h d hρ n N y C) :
    (d.toBase h hρ).ringModCut s (n + 1) (n + 2) ((fc c)^[N] y) ≤
      2 ^ C.card * (d.toBase h hρ).ringModCut (s + N) (n + N + 1) (n + N + 2) y := by
  set B := d.toBase h hρ with hB
  set a : ℕ → ℝ≥0∞ := fun j =>
    B.ringModCut (s + (N - j)) (n + (N - j) + 1) (n + (N - j) + 2) ((fc c)^[j] y) with ha
  set w : ℕ → ℝ≥0∞ := fun j => if j ∈ C then 2 else 1 with hw
  have hstep : ∀ j < N, a (j + 1) ≤ w j * a j := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, j + k + 1 = N := ⟨N - j - 1, by omega⟩
    have e1 : N - (j + 1) = k := by omega
    have e2 : N - j = k + 1 := by omega
    simp only [ha, hw, e1, e2, Function.iterate_succ_apply' (fc c) j y]
    have hx : (fc c)^[j] y ∈ B.domain (n + k + 1 + 2) :=
      PuzzleBase.iterate_mem_domain (by rwa [show n + k + 1 + 2 + j = n + N + 2 by omega])
    by_cases hjC : j ∈ C
    · rw [ite_eq_left hjC]
      exact B.ringModCut_le_two_mul (a := n + k + 1) (b := n + k + 2) (s := s + k) (by omega)
        (by omega) hx (hO.1 j k hk hjC)
    · rw [ite_eq_right hjC, one_mul]
      have hx1 : (fc c)^[j] y ∈ B.domain (n + k + 1) :=
        B.mem_domain_of_le (by omega) hx
      exact B.ringModCut_le_of_injOn (a := n + k + 1) (b := n + k + 2) (s := s + k) (by omega)
        (by omega) hx (puzzle_piece_injOn h hc d hρ (n + k) hx1 (hO.2 j k hk hjC))
  have hchain := chain_le hstep
  have hprod : ∏ j ∈ Finset.range N, w j = 2 ^ C.card := by
    simp only [hw]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hC]
  rw [hprod] at hchain
  simpa [ha, Nat.add_comm] using hchain

/-- **The modulus of the cut rings around a first return** (stage S4, Problem 4.3). Over a ray datum,
let `k + 1` be the first return time of the critical orbit to `P_m(0)` and `m ≤ n`. For every cut level
`s ≥ n + 1`, the cut ring of depth `n + 1` around the return value `v = f^{k+1}(0)` has at most twice the
cut modulus of the ring `k + 1` levels deeper around the critical point. No ring around `0` is required
to be genuine: this holds for a pinched return. -/
theorem pacman_cut_ring_modulus {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {m k n s : ℕ}
    (hP : (d.toBase h hρ).IsPacman m (k + 1)) (hmn : m ≤ n)
    (hy : (0 : ℂ) ∈ (d.toBase h hρ).domain (n + k + 3)) (hs : n + 1 ≤ s) :
    (d.toBase h hρ).ringModCut s (n + 1) (n + 2) ((fc c)^[k + 1] 0) ≤
      2 * (d.toBase h hρ).ringModCut (s + (k + 1)) (n + (k + 1) + 1) (n + (k + 1) + 2) 0 := by
  have hO := pacman_orbitSteps h d hρ hP hmn hy
  have hy2 : (0 : ℂ) ∈ (d.toBase h hρ).domain (n + (k + 1) + 2) := by
    rw [show n + (k + 1) + 2 = n + k + 3 by omega]; exact hy
  have := cut_ring_modulus_orbit h hc d hρ (N := k + 1) hs hy2 (C := {0}) (by simp) hO
  simpa using this

end

end MLC.Quadratic
