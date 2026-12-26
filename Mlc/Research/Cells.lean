import Mlc.Research.RayLift

/-!
# Cells around a periodic point with several rays

A **cell** at a repelling periodic point `ζ` of `f_c` is a finite set `S` of pairs of rays `(A_d, B_d)`, each inside a sector `(lo_d, hi_d)`
between two rays that land at `ζ`, with disjoint sectors (`PairData`, `Cell`). Each pair lands together, at a point that falls on a marked
periodic point `Z_i` without meeting the critical point. The region of the cell is `K_c` without the sides of its pairs.

* **`Cell.pull`**: let `G` be a branch of the inverse of `f_c^M` near the region of a cell. The pairs of the cell pulled back by `G` land
  together at `G(v_d)`, their angles are given by the angles of the sectors at `G(ζ)`, and the region that they bound is inside the image of
  the region of the cell. There is no condition on the number of sectors.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

open scoped Classical in
/-- The landing point of the dynamical ray `θ` (if any). -/
def lp (c : ℂ) (θ : ℝ) : ℂ := if h : ∃ w, Lands c θ w then h.choose else 0

lemma Lands.lp_eq {θ : ℝ} {w : ℂ} (h : Lands c θ w) : lp c θ = w := by
  have h' : ∃ w, Lands c θ w := ⟨w, h⟩
  unfold lp
  rw [dite_eq_left h']
  exact tendsto_nhds_unique h'.choose_spec h

/-- A pair of rays `A < B` in the sector `(lo, hi)`; the pair falls on the marked point `i` after `m` steps. -/
structure PairData where
  lo : ℝ
  A : ℝ
  B : ℝ
  hi : ℝ
  m : ℕ
  i : ℕ

/-- The conditions on the angles of a pair, for the period `p`. -/
structure PairData.Good (d : PairData) (p : ℕ) : Prop where
  lt₁ : d.lo < d.A
  lt₂ : d.A < d.B
  lt₃ : d.B < d.hi
  le : d.hi ≤ d.lo + 1
  per_lo : ∃ m : ℤ, (2 : ℝ) ^ p * d.lo = d.lo + m
  per_hi : ∃ m : ℤ, (2 : ℝ) ^ p * d.hi = d.hi + m
  per_A : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ d.m * d.A) = 2 ^ d.m * d.A + m
  per_B : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ d.m * d.B) = 2 ^ d.m * d.B + m

/-- The sectors of a finite set of pairs are disjoint modulo `1`. -/
def SectorsDisjoint (S : Finset PairData) : Prop :=
  ∀ d ∈ S, ∀ e ∈ S, ∀ m : ℤ, d.lo + m < e.hi → e.lo < d.hi + m → d = e ∧ m = 0

/-- **A cell** at the point `ζ`; `Z i`, `i < n`, are the marked periodic points. -/
structure Cell (c : ℂ) (p n : ℕ) (Z : ℕ → ℂ) (ζ : ℂ) (S : Finset PairData) : Prop where
  nonempty : S.Nonempty
  good : ∀ d ∈ S, d.Good p
  disj : SectorsDisjoint S
  lo : ∀ d ∈ S, Lands c d.lo ζ
  hi : ∀ d ∈ S, Lands c d.hi ζ
  pair : ∀ d ∈ S, Lands c d.A (lp c d.A) ∧ Lands c d.B (lp c d.A)
  ne : ∀ d ∈ S, lp c d.A ≠ ζ
  falls : ∀ d ∈ S, d.i < n ∧ (fc c)^[d.m] (lp c d.A) = Z d.i ∧ deriv ((fc c)^[d.m]) (lp c d.A) ≠ 0

/-- The region of a cell. -/
def cellRegion (c : ℂ) (S : Finset PairData) : Set ℂ := regionK c S (fun d => d.A) (fun d => d.B) (fun d => lp c d.A)

namespace Cell

variable {p n : ℕ} {Z : ℕ → ℂ} {ζ : ℂ} {S : Finset PairData}

lemma ab (C : Cell c p n Z ζ S) : ∀ d ∈ S, d.A < d.B ∧ d.B < d.A + 1 := fun d hd => by
  have g := C.good d hd
  exact ⟨g.lt₂, by linarith [g.lt₁, g.lt₃, g.le]⟩

/-- The angles outside the pair in its sector are outside all the pairs. -/
lemma outside (C : Cell c p n Z ζ S) {d : PairData} (hd : d ∈ S) {φ : ℝ} (h1 : d.lo ≤ φ) (h2 : φ ≤ d.hi)
    (h3 : φ ≤ d.A ∨ d.B ≤ φ) : ∀ e ∈ S, ∀ m : ℤ, ¬ (e.A < φ + m ∧ φ + m < e.B) := by
  rintro e he m ⟨g1, g2⟩
  have ge := C.good e he
  have gd := C.good d hd
  obtain ⟨rfl, rfl⟩ := C.disj d hd e he m (by linarith [ge.lt₃]) (by linarith [ge.lt₁])
  rw [Int.cast_zero, add_zero] at g1 g2
  rcases h3 with h | h <;> linarith

lemma center_mem (C : Cell c p n Z ζ S) (hc : c ∈ MandelbrotSet) : ζ ∈ cellRegion c S := by
  obtain ⟨d, hd⟩ := C.nonempty
  refine mem_regionK.2 ⟨landing_mem_K hc (C.lo d hd), fun e he hs => ?_⟩
  obtain ⟨m, hm⟩ := PtSide.angle hc (C.ab e he).1 (C.ab e he).2 (C.pair e he).1 (C.pair e he).2 hs (C.lo d hd)
  exact C.outside hd le_rfl (by linarith [(C.good d hd).lt₁, (C.good d hd).lt₂, (C.good d hd).lt₃]) (Or.inl (C.good d hd).lt₁.le)
    e he m hm

lemma landing_mem (C : Cell c p n Z ζ S) (hc : c ∈ MandelbrotSet) {d : PairData} (hd : d ∈ S) : lp c d.A ∈ cellRegion c S := by
  refine mem_regionK.2 ⟨landing_mem_K hc (C.pair d hd).1, fun e he hs => ?_⟩
  obtain ⟨m, hm⟩ := PtSide.angle hc (C.ab e he).1 (C.ab e he).2 (C.pair e he).1 (C.pair e he).2 hs (C.pair d hd).1
  exact C.outside hd (C.good d hd).lt₁.le (by linarith [(C.good d hd).lt₂, (C.good d hd).lt₃]) (Or.inl le_rfl) e he m hm

/-- **The pull-back of a cell** by a branch `G` of the inverse of `f_c^M`; `lo' d`, `hi' d` are the angles of the sector of `d` at
`G(ζ)`. -/
theorem pull (C : Cell c p n Z ζ S) (hc : c ∈ MandelbrotSet) {M : ℕ} {G : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hSO : cellRegion c S ⊆ O) (hGc : ContinuousOn G O) (hG : ∀ u ∈ O, (fc c)^[M] (G u) = u)
    (hGd : ∀ u ∈ O, deriv ((fc c)^[M]) (G u) ≠ 0) {lo' hi' : PairData → ℝ}
    (hlo : ∀ d ∈ S, (∃ i : ℤ, (2 : ℝ) ^ M * lo' d = d.lo + i) ∧ Lands c (lo' d) (G ζ))
    (hhi : ∀ d ∈ S, (∃ i : ℤ, (2 : ℝ) ^ M * hi' d = d.hi + i) ∧ Lands c (hi' d) (G ζ))
    (hlh : ∀ d ∈ S, lo' d < hi' d ∧ hi' d ≤ lo' d + 1) {a b : PairData → ℝ}
    (ea : ∀ d, a d = lo' d + (d.A - d.lo) / 2 ^ M) (eb : ∀ d, b d = hi' d + (d.B - d.hi) / 2 ^ M) :
    (∀ d ∈ S, Lands c (a d) (G (lp c d.A)) ∧ Lands c (b d) (G (lp c d.A))) ∧
      (∀ d ∈ S, lo' d < a d ∧ a d < b d ∧ b d < hi' d) ∧
      regionK c S a b (fun d => G (lp c d.A)) ⊆ G '' cellRegion c S := by
  have h2 : (0 : ℝ) < 2 ^ M := by positivity
  obtain ⟨s₀, hs₀, hlev⟩ := exists_level hc S C.ab C.pair hO hSO
  have hζO := hSO (C.center_mem hc)
  have hvO : ∀ d ∈ S, lp c d.A ∈ O := fun d hd => hSO (C.landing_mem hc hd)
  have hland : ∀ d ∈ S, Lands c (a d) (G (lp c d.A)) ∧ Lands c (b d) (G (lp c d.A)) := by
    intro d hd
    have g := C.good d hd
    constructor
    · rw [ea]
      refine lands_of_lift hc hO hGc hG hGd (hlo d hd).1 (C.lo d hd) hζO (C.pair d hd).1 (hvO d hd) (hlo d hd).2 hs₀ ?_
      intro φ hφ s hs hs'
      rw [uIcc_of_le g.lt₁.le] at hφ
      exact dynRay_mem_of_level hc C.ab C.pair hlev hs hs' (C.outside hd hφ.1 (by linarith [hφ.2, g.lt₂, g.lt₃]) (Or.inl hφ.2))
    · rw [eb]
      refine lands_of_lift hc hO hGc hG hGd (hhi d hd).1 (C.hi d hd) hζO (C.pair d hd).2 (hvO d hd) (hhi d hd).2 hs₀ ?_
      intro φ hφ s hs hs'
      rw [uIcc_of_ge g.lt₃.le] at hφ
      exact dynRay_mem_of_level hc C.ab C.pair hlev hs hs' (C.outside hd (by linarith [hφ.1, g.lt₁, g.lt₂]) hφ.2 (Or.inr hφ.1))
  have hord : ∀ d ∈ S, lo' d < a d ∧ a d < b d ∧ b d < hi' d := by
    intro d hd
    have g := C.good d hd
    obtain ⟨⟨i, hi⟩, -⟩ := hlo d hd
    obtain ⟨⟨j, hj⟩, -⟩ := hhi d hd
    obtain ⟨o1, o2⟩ := hlh d hd
    have p1 : 0 < (d.A - d.lo) / 2 ^ M := div_pos (by linarith [g.lt₁]) h2
    have p2 : (d.B - d.hi) / 2 ^ M < 0 := div_neg_of_neg_of_pos (by linarith [g.lt₃]) h2
    refine ⟨by rw [ea]; linarith, ?_, by rw [eb]; linarith⟩
    -- `2^M (hi' - lo') ≥ hi - lo`
    have h3 : d.hi - d.lo ≤ 2 ^ M * (hi' d - lo' d) := by
      have e : 2 ^ M * (hi' d - lo' d) = d.hi - d.lo + ((j - i : ℤ) : ℝ) := by push_cast; rw [mul_sub, hi, hj]; ring
      have pos : 0 < 2 ^ M * (hi' d - lo' d) := mul_pos h2 (by linarith)
      have : ((-1 : ℤ) : ℝ) < ((j - i : ℤ) : ℝ) := by rw [e] at pos; push_cast at pos ⊢; linarith [g.le]
      have h0 : (0 : ℤ) ≤ j - i := by have := Int.cast_lt.1 this; omega
      have h0' : (0 : ℝ) ≤ ((j - i : ℤ) : ℝ) := by exact_mod_cast h0
      linarith
    have h4 : a d * 2 ^ M < b d * 2 ^ M := by
      rw [ea, eb, add_mul, add_mul, div_mul_cancel₀ _ h2.ne', div_mul_cancel₀ _ h2.ne']
      nlinarith [g.lt₂]
    exact lt_of_mul_lt_mul_right h4 h2.le
  refine ⟨hland, hord, ?_⟩
  refine region_subset_image hc S hO hSO hGc hG hGd C.ab (fun d hd => ?_) (fun d hd => ?_) C.pair hland (fun d _ => rfl)
    (C.center_mem hc) fun d hd hs => ?_
  · obtain ⟨o1, o2, o3⟩ := hord d hd
    exact ⟨o2, by linarith [(hlh d hd).2]⟩
  · obtain ⟨⟨i, hi⟩, -⟩ := hlo d hd
    obtain ⟨⟨j, hj⟩, -⟩ := hhi d hd
    refine ⟨⟨-i, ?_⟩, ⟨-j, ?_⟩⟩
    · rw [ea, mul_add, hi, mul_div_cancel₀ _ h2.ne']; push_cast; ring
    · rw [eb, mul_add, hj, mul_div_cancel₀ _ h2.ne']; push_cast; ring
  · obtain ⟨o1, o2, o3⟩ := hord d hd
    obtain ⟨m, hm1, hm2⟩ := PtSide.angle hc o2 (by linarith [(hlh d hd).2]) (hland d hd).1 (hland d hd).2 hs (hlo d hd).2
    have q1 : ((0 : ℤ) : ℝ) < m := by push_cast; linarith
    have q2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [(hlh d hd).2]
    have := Int.cast_lt.1 q1
    have := Int.cast_lt.1 q2
    omega

end Cell

end

end MLC.Quadratic
