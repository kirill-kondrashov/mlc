import Mlc.Research.ItineraryLanding

/-!
# The domain of a cell given by itineraries

Let `ζ` be a periodic point with the rays `lo_d`, `hi_d` of one itinerary, and one pair `lo_d < A_d < B_d < hi_d` in each sector, such that all the
angles `2^n θ` in the sector are between `A_d` and `B_d` (`SectorCell`). Let `W` be the word of a period of the rays of `ζ`.

* `Opp c θ u d`: the side of the pair `d`, pulled back by the word `u`, that contains the pull-back of `ζ`.
* `SectorCell.bij_step`: `f_c` maps the intersection of these sides for `b :: u` bijectively onto the one for `u`, if `b :: u` is a suffix of `W`.
* `SectorCell.isPreconnected`: the intersection is connected, since any two of the sides cover the plane.
* **`SectorCell.trivialFibre`**: one such cell gives cells in every neighbourhood of `ζ`, by `TrivialFibre.of_cell`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

open Itin

noncomputable section

variable {c : ℂ} {θ : ℝ} {k p : ℕ}

/-- One pair in every sector of a periodic point, with the word `W` of a period. -/
structure SectorCell (θ η : ℝ) (W : List ℤ) (S : Finset PairData) : Prop where
  ne : W ≠ []
  nonempty : S.Nonempty
  lt : ∀ d ∈ S, d.lo < d.A ∧ d.A < d.B ∧ d.B < d.hi ∧ d.hi ≤ d.lo + 1
  disj : SectorsDisjoint S
  per : Cong (2 ^ W.length * η) η
  start : Starts θ W η
  same : ∀ d ∈ S, Same θ d.lo η ∧ Same θ d.hi η
  fix : ∃ m : ℤ, ∀ d ∈ S, G θ W d.lo = d.lo + m ∧ G θ W d.hi = d.hi + m
  fin : ∀ d ∈ S, FinOrb d.A ∧ FinOrb d.B
  sameAB : ∀ d ∈ S, Same θ d.A d.B
  not_same : ∀ d ∈ S, ¬ Same θ d.A η
  not_theta : ∀ d ∈ S, ∀ n : ℕ, ¬ Cong (2 ^ n * d.A) θ ∧ ¬ Cong (2 ^ n * d.B) θ
  gap : ∀ d ∈ S, ∀ (n : ℕ) (m : ℤ), 2 ^ n * θ + m ∉ Ioc d.lo d.A ∧ 2 ^ n * θ + m ∉ Ico d.B d.hi
  cover : ∀ u u', W = u' ++ u → ∃ d ∈ S, ∃ m : ℤ, θ + m ∈ Ioo (G θ u d.lo) (G θ u d.hi)

/-- The side of the pull-back of the pair `d` by the word `u` that contains the pull-back of the centre. -/
def Opp (c : ℂ) (θ : ℝ) (u : List ℤ) (d : PairData) : Set ℂ := sideSet c (G θ u d.B) (G θ u d.A + 1) (lp c (G θ u d.A))

lemma sideSet_add_int (a b : ℝ) (w : ℂ) (m : ℤ) : sideSet c (a + m) (b + m) w = sideSet c a b w := by
  ext x
  refine ⟨fun h => ?_, fun h => PtSide.add_int h m⟩
  have := PtSide.add_int h (-m)
  rwa [show a + (m : ℝ) + ((-m : ℤ) : ℝ) = a by push_cast; ring, show b + (m : ℝ) + ((-m : ℤ) : ℝ) = b by push_cast; ring] at this

/-- An angle that neither falls on `θ` nor is in the orbit of `θ` has pull-backs that do not meet `θ`. -/
lemma off_G {x : ℝ} (h1 : ∀ n : ℕ, ¬ Cong (2 ^ n * x) θ) (h2 : ∀ n : ℕ, ¬ Cong x (2 ^ n * θ)) (u : List ℤ) : Off θ (G θ u x) := by
  intro n m e
  have hc : Cong (2 ^ (n + 1) * G θ u x) θ := ⟨m, e⟩
  have hG := pow_G (θ := θ) u x
  rcases le_total u.length (n + 1) with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, add_comm, pow_add, mul_assoc] at hc
    exact h1 j ((hG.mul_pow j).symm.trans hc)
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    have := hc.mul_pow j
    rw [← mul_assoc, ← pow_add, add_comm j, ← hj] at this
    exact h2 j (hG.symm.trans this)

lemma FinOrb.of_falls {x y : ℝ} {n : ℕ} (h : Cong (2 ^ n * x) y) (hy : FinOrb y) : FinOrb x := by
  obtain ⟨k, p, hp, e⟩ := hy
  refine ⟨k + n, p, hp, ?_⟩
  have := ((h.mul_pow (k + p)).trans e).trans (h.mul_pow k).symm
  rwa [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, show k + p + n = k + n + p by ring] at this

/-- On an interval `(x, T]` without angles of the orbit of `θ` a branch is affine. -/
lemma G_affine {x y : ℝ} (hxy : x ≤ y) (h : ∀ (n : ℕ) (m : ℤ), 2 ^ n * θ + m ∉ Ioc x y) (u : List ℤ) :
    G θ u y = G θ u x + (y - x) / 2 ^ u.length ∧ ∀ m : ℤ, θ + m ∉ Ioc (G θ u x) (G θ u y) := by
  have key : ∀ u : List ℤ, G θ u y = G θ u x + (y - x) / 2 ^ u.length → ∀ m : ℤ, θ + m ∉ Ioc (G θ u x) (G θ u y) := by
    intro u hu m hm
    have h2 : (0 : ℝ) < 2 ^ u.length := by positivity
    obtain ⟨l, hl⟩ := pow_G (θ := θ) u x
    refine h u.length (2 ^ u.length * m - l) ?_
    have e : 2 ^ u.length * θ + ((2 ^ u.length * m - l : ℤ) : ℝ) = 2 ^ u.length * (θ + m) - l := by push_cast; ring
    rw [e]
    rw [hu] at hm
    have h1 := mul_lt_mul_of_pos_left hm.1 h2
    have h3 := mul_le_mul_of_nonneg_left hm.2 h2.le
    rw [mul_add _ (G θ u x), mul_div_cancel₀ _ h2.ne', hl] at h3
    rw [hl] at h1
    exact ⟨by linarith, by linarith⟩
  suffices hu : G θ u y = G θ u x + (y - x) / 2 ^ u.length from ⟨hu, key u hu⟩
  induction u with
  | nil => simp [G]
  | cons b u ih =>
    have hno := key u ih
    have hle := (G_strictMono θ u).monotone hxy
    have hf : ⌊G θ u y - θ⌋ = ⌊G θ u x - θ⌋ := by
      refine le_antisymm ?_ (Int.floor_mono (by linarith))
      by_contra hcon
      push Not at hcon
      refine hno ⌊G θ u y - θ⌋ ⟨?_, by linarith [Int.floor_le (G θ u y - θ)]⟩
      have h1 : (⌊G θ u x - θ⌋ : ℝ) + 1 ≤ ⌊G θ u y - θ⌋ := by exact_mod_cast hcon
      linarith [Int.lt_floor_add_one (G θ u x - θ)]
    simp only [G, gb, hf, List.length_cons, pow_succ]
    rw [ih]; field_simp; ring

/-- The same for an interval `[y, z)`, if no pull-back of `z` is `θ`. -/
lemma G_affine_right {y z : ℝ} (hyz : y ≤ z) (h : ∀ (n : ℕ) (m : ℤ), 2 ^ n * θ + m ∉ Ico y z) (u : List ℤ)
    (hz : ∀ v v', u = v' ++ v → ∀ m : ℤ, θ + m ≠ G θ v z) :
    G θ u y = G θ u z + (y - z) / 2 ^ u.length ∧ ∀ m : ℤ, θ + m ∉ Ico (G θ u y) (G θ u z) := by
  have key : ∀ u : List ℤ, G θ u y = G θ u z + (y - z) / 2 ^ u.length → ∀ m : ℤ, θ + m ∉ Ico (G θ u y) (G θ u z) := by
    intro u hu m hm
    have h2 : (0 : ℝ) < 2 ^ u.length := by positivity
    obtain ⟨l, hl⟩ := pow_G (θ := θ) u z
    refine h u.length (2 ^ u.length * m - l) ?_
    have e : 2 ^ u.length * θ + ((2 ^ u.length * m - l : ℤ) : ℝ) = 2 ^ u.length * (θ + m) - l := by push_cast; ring
    rw [e]
    rw [hu] at hm
    have h1 := mul_le_mul_of_nonneg_left hm.1 h2.le
    have h3 := mul_lt_mul_of_pos_left hm.2 h2
    rw [mul_add _ (G θ u z), mul_div_cancel₀ _ h2.ne', hl] at h1
    rw [hl] at h3
    exact ⟨by linarith, by linarith⟩
  suffices hu : G θ u y = G θ u z + (y - z) / 2 ^ u.length from ⟨hu, key u hu⟩
  induction u with
  | nil => simp [G]
  | cons b u ih =>
    have ih := ih fun v v' e => hz v (b :: v') (by rw [e]; rfl)
    have hno := key u ih
    have hne := hz u [b] rfl
    have hle := (G_strictMono θ u).monotone hyz
    have hf : ⌊G θ u y - θ⌋ = ⌊G θ u z - θ⌋ := by
      refine le_antisymm (Int.floor_mono (by linarith)) ?_
      by_contra hcon
      push Not at hcon
      have h1 : (⌊G θ u y - θ⌋ : ℝ) + 1 ≤ ⌊G θ u z - θ⌋ := by exact_mod_cast hcon
      exact hno ⌊G θ u z - θ⌋ ⟨by linarith [Int.lt_floor_add_one (G θ u y - θ)],
        lt_of_le_of_ne (by linarith [Int.floor_le (G θ u z - θ)]) (hne _)⟩
    simp only [G, gb, hf, List.length_cons, pow_succ]
    rw [ih]; field_simp; ring

namespace SectorCell

variable {η : ℝ} {W : List ℤ} {S : Finset PairData}

section Angles

variable (C : SectorCell θ η W S)
include C

lemma len : 1 ≤ W.length := List.length_pos_iff.2 C.ne

/-- The rays of the centre. -/
lemma per_of_same {x : ℝ} (hx : FinOrb x) (hs : Same θ x η) : Cong (2 ^ W.length * x) x := period_of_same C.per hx hs

lemma not_orbit {d : PairData} (hd : d ∈ S) (n : ℕ) : ¬ Cong d.A (2 ^ n * θ) ∧ ¬ Cong d.B (2 ^ n * θ) := by
  obtain ⟨h1, h2, h3, h4⟩ := C.lt d hd
  constructor <;> rintro ⟨m, e⟩
  · exact (C.gap d hd n m).1 (by rw [← e]; exact ⟨h1, le_rfl⟩)
  · exact (C.gap d hd n m).2 (by rw [← e]; exact ⟨le_rfl, h3⟩)

lemma offA {d : PairData} (hd : d ∈ S) (u : List ℤ) : Off θ (G θ u d.A) ∧ Off θ (G θ u d.B) :=
  ⟨off_G (fun n => (C.not_theta d hd n).1) (fun n => (C.not_orbit hd n).1) u,
    off_G (fun n => (C.not_theta d hd n).2) (fun n => (C.not_orbit hd n).2) u⟩

lemma width {d : PairData} (hd : d ∈ S) (u : List ℤ) : G θ u d.A < G θ u d.B ∧ G θ u d.B < G θ u d.A + 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := C.lt d hd
  refine ⟨G_strictMono θ u h2, ?_⟩
  rw [← G_add_one]; exact G_strictMono θ u (by linarith)

/-- The position of a pair with respect to another one. -/
lemma position {d e : PairData} (hd : d ∈ S) (he : e ∈ S) (hne : e ≠ d) (u : List ℤ) : ∃ m : ℤ, G θ u d.B < G θ u e.A + m ∧
    G θ u e.B + m < G θ u d.A + 1 := by
  obtain ⟨a1, a2, a3, a4⟩ := C.lt d hd
  obtain ⟨b1, b2, b3, b4⟩ := C.lt e he
  set m : ℤ := -⌊e.lo - d.lo⌋ with hm
  have m1 : d.lo ≤ e.lo + m := by rw [hm]; push_cast; linarith [Int.floor_le (e.lo - d.lo)]
  have m2 : e.lo + m < d.lo + 1 := by rw [hm]; push_cast; linarith [Int.lt_floor_add_one (e.lo - d.lo)]
  have h1 : d.hi ≤ e.lo + m := by
    by_contra hcon
    push Not at hcon
    exact hne (C.disj e he d hd m hcon (by linarith)).1
  have h2 : e.hi + m ≤ d.lo + 1 := by
    by_contra hcon
    push Not at hcon
    exact hne (C.disj e he d hd (m - 1) (by push_cast; linarith) (by push_cast; linarith)).1
  refine ⟨m, ?_, ?_⟩
  · rw [← G_add_int]; exact G_strictMono θ u (by linarith)
  · rw [← G_add_int, ← G_add_one]; exact G_strictMono θ u (by linarith)

end Angles

section Land

variable (H : RayAtValue c θ k p) (C : SectorCell θ η W S)
include H C

omit H in
lemma finOrb_lo {d : PairData} (hd : d ∈ S) : FinOrb d.lo ∧ FinOrb d.hi := by
  -- `lo` and `hi` are fixed by the branch of `W`
  obtain ⟨m, hm⟩ := C.fix
  obtain ⟨h1, h2⟩ := hm d hd
  have aux : ∀ {x : ℝ}, G θ W x = x + m → FinOrb x := fun {x} hx => by
    have := pow_G (θ := θ) W x
    rw [hx] at this
    exact FinOrb.of_periodic C.len (((cong_add_int x m).mul_pow _).symm.trans this)
  exact ⟨aux h1, aux h2⟩

omit H in
lemma per_lo {d : PairData} (hd : d ∈ S) : Cong (2 ^ W.length * d.lo) d.lo ∧ Cong (2 ^ W.length * d.hi) d.hi :=
  ⟨C.per_of_same (C.finOrb_lo hd).1 (C.same d hd).1, C.per_of_same (C.finOrb_lo hd).2 (C.same d hd).2⟩

lemma lands_pair {d : PairData} (hd : d ∈ S) (u : List ℤ) :
    Lands c (G θ u d.A) (lp c (G θ u d.A)) ∧ Lands c (G θ u d.B) (lp c (G θ u d.A)) := by
  have fA := FinOrb.of_falls (pow_G (θ := θ) u d.A) (C.fin d hd).1
  have fB := FinOrb.of_falls (pow_G (θ := θ) u d.B) (C.fin d hd).2
  refine ⟨lands_of_finOrb H.mem fA, ?_⟩
  rw [← H.landing_eq fA fB (C.offA hd u).1 (C.offA hd u).2 (same_G (C.sameAB d hd) u)]
  exact lands_of_finOrb H.mem fB

omit H C in
/-- The pull-back of a ray of the centre by a suffix of `W` is periodic. -/
lemma suffix_periodic {x : ℝ} {u u' : List ℤ} (hW : W = u' ++ u) {m : ℤ} (hx : G θ W x = x + m) (hp : Cong (2 ^ W.length * x) x) :
    Cong (2 ^ W.length * G θ u x) (G θ u x) := by
  have h1 : Cong (G θ u x) (2 ^ u'.length * x) := by
    have := pow_G (θ := θ) u' (G θ u x)
    rw [← G_append, ← hW, hx] at this
    exact this.symm.trans ((cong_add_int x m).mul_pow _)
  have h2 := (h1.mul_pow W.length).trans (Cong.trans ⟨0, by push_cast; ring⟩ (hp.mul_pow u'.length))
  exact h2.trans h1.symm

/-- The rays of the pull-back of the centre. -/
lemma lands_center {d e : PairData} (hd : d ∈ S) (he : e ∈ S) {u u' : List ℤ} (hW : W = u' ++ u) :
    Lands c (G θ u d.lo) (lp c (G θ u e.lo)) ∧ Lands c (G θ u d.hi) (lp c (G θ u e.lo)) := by
  obtain ⟨m, hm⟩ := C.fix
  have pe := suffix_periodic hW (hm e he).1 (C.per_lo he).1
  have p1 := suffix_periodic hW (hm d hd).1 (C.per_lo hd).1
  have p2 := suffix_periodic hW (hm d hd).2 (C.per_lo hd).2
  have s1 := same_G ((C.same e he).1.trans (C.same d hd).1.symm) u
  have s2 := same_G ((C.same e he).1.trans (C.same d hd).2.symm) u
  constructor
  · rw [← H.landing_eq_periodic C.len pe p1 s1]; exact (H.landing_rep C.len p1).1
  · rw [← H.landing_eq_periodic C.len pe p2 s2]; exact (H.landing_rep C.len p2).1

/-- The centre is not the landing point of a pair. -/
lemma center_ne {d : PairData} (hd : d ∈ S) {u u' : List ℤ} (hW : W = u' ++ u) : lp c (G θ u d.A) ≠ lp c (G θ u d.lo) := by
  intro e
  obtain ⟨m, hm⟩ := C.fix
  have p1 := suffix_periodic hW (hm d hd).1 (C.per_lo hd).1
  obtain ⟨l1, l2, -⟩ := H.landing_rep C.len p1
  have hs := H.same_of_lands (C.offA hd u).1 (off_of_periodic H.off C.len p1) (by rw [← e]; exact (C.lands_pair H hd u).1) l1
    (H.periodic_ne C.len l2)
  have h2 := ((pow_G u d.A).symm.same.trans (hs.mul_pow u.length)).trans (pow_G u d.lo).same
  exact C.not_same d hd (h2.trans (C.same d hd).1)

/-- Different pairs have different landing points. -/
lemma landing_ne {d e : PairData} (hd : d ∈ S) (he : e ∈ S) (hne : e ≠ d) {u u' : List ℤ} (hW : W = u' ++ u) :
    lp c (G θ u e.A) ≠ lp c (G θ u d.A) := by
  intro h
  obtain ⟨a1, a2, a3, a4⟩ := C.lt d hd
  obtain ⟨b1, b2, b3, b4⟩ := C.lt e he
  have hm := G_strictMono θ u
  have hlt : d.hi < d.lo + 1 := by
    refine lt_of_le_of_ne a4 fun h1 => ?_
    set m : ℤ := -⌊e.lo - d.lo⌋ with hmdef
    have m1 : d.lo ≤ e.lo + m := by rw [hmdef]; push_cast; linarith [Int.floor_le (e.lo - d.lo)]
    have m2 : e.lo + m < d.lo + 1 := by rw [hmdef]; push_cast; linarith [Int.lt_floor_add_one (e.lo - d.lo)]
    exact hne (C.disj e he d hd m (by linarith) (by linarith)).1
  obtain ⟨l1, l2⟩ := C.lands_center H hd hd hW
  have hw : G θ u d.hi < G θ u d.lo + 1 := by rw [← G_add_one]; exact hm hlt
  have hs : PtSide (psiU c) (G θ u d.lo) (G θ u d.hi) (lp c (G θ u d.lo)) (lp c (G θ u d.A)) :=
    (isInvBottcher_psiU H.mem).ptSide_of_landing hw (tendsto_extRay_of_dynRay l1) (hm a1) (hm (by linarith))
      (tendsto_extRay_of_dynRay (C.lands_pair H hd u).1) (C.center_ne H hd hW)
  obtain ⟨m, g1, g2⟩ := PtSide.angle H.mem (hm (by linarith)) hw l1 l2 hs (by rw [← h]; exact (C.lands_pair H he u).1)
  rw [← G_add_int] at g1 g2
  have g1' := hm.lt_iff_lt.1 g1
  have g2' := hm.lt_iff_lt.1 g2
  exact hne (C.disj e he d hd m (by linarith) (by linarith)).1

/-! ## The sides -/

lemma isOpen_opp {d : PairData} (hd : d ∈ S) (u : List ℤ) : IsOpen (Opp c θ u d) ∧ IsPreconnected (Opp c θ u d) := by
  obtain ⟨h1, h2⟩ := C.width hd u
  obtain ⟨l1, l2⟩ := C.lands_pair H hd u
  exact ⟨isOpen_sideSet H.mem h2 (by linarith) l2 l1.add_one, isPreconnected_sideSet H.mem h2 (by linarith) l2 l1.add_one⟩

/-- Off the side `Opp` a point is on the graph of the pair or behind it. -/
lemma not_mem_opp {d : PairData} (hd : d ∈ S) (u : List ℤ) {x : ℂ} : x ∉ Opp c θ u d ↔
    x ∈ rayGraph (psiU c) (G θ u d.A) (G θ u d.B) (lp c (G θ u d.A)) ∨ x ∈ sideSet c (G θ u d.A) (G θ u d.B) (lp c (G θ u d.A)) := by
  obtain ⟨h1, h2⟩ := C.width hd u
  obtain ⟨l1, l2⟩ := C.lands_pair H hd u
  constructor
  · intro hx
    by_contra hcon
    push Not at hcon
    exact hcon.2 ((side_or_opposite H.mem h1 h2 l1 l2 hcon.1).resolve_right hx)
  · rintro (hx | hx) h
    · refine PtSide.not_mem h ?_
      have e : extRay (psiU c) (G θ u d.A + 1) = extRay (psiU c) (G θ u d.A) := by
        funext s; have := extRay_add_int (psiU c) (G θ u d.A) 1 s; push_cast at this; exact this
      rcases hx with hx | ⟨s, hs, hx | hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨s, hs, Or.inr (by rw [e]; exact hx)⟩
      · exact Or.inr ⟨s, hs, Or.inl hx⟩
    · exact not_side_opposite H.mem h1 h2 l1 l2 hx h

/-- Two of the sides cover the plane. -/
lemma mem_opp_of_not_mem {d e : PairData} (hd : d ∈ S) (he : e ∈ S) (hne : e ≠ d) {u u' : List ℤ} (hW : W = u' ++ u) {x : ℂ}
    (hx : x ∉ Opp c θ u e) : x ∈ Opp c θ u d := by
  have hψ := isInvBottcher_psiU H.mem
  obtain ⟨m, m1, m2⟩ := C.position hd he hne u
  obtain ⟨h1, h2⟩ := C.width hd u
  obtain ⟨h1', h2'⟩ := C.width he u
  obtain ⟨l1, l2⟩ := C.lands_pair H hd u
  obtain ⟨l1', l2'⟩ := C.lands_pair H he u
  have t1 := tendsto_extRay_of_dynRay (Lands.cong l1' (cong_add_int _ m).symm)
  have t2 := tendsto_extRay_of_dynRay (Lands.cong l2' (cong_add_int _ m).symm)
  rcases (C.not_mem_opp H he u).1 hx with hx | hx
  · rw [← rayGraph_add_int (psiU c) _ _ _ m] at hx
    exact hψ.ptSide_of_mem_rayGraph (by linarith) (tendsto_extRay_of_dynRay l2) ⟨m1, by linarith⟩ ⟨by linarith, m2⟩ t1
      (C.landing_ne H hd he hne hW) hx
  · exact PtSide.mono hψ H.mem m1 m2 (by linarith) t1 t2 (tendsto_extRay_of_dynRay l1.add_one) (PtSide.add_int hx m)

/-- **The intersection of the sides is connected.** -/
theorem isPreconnected {u u' : List ℤ} (hW : W = u' ++ u) : IsPreconnected (⋂ d ∈ S, Opp c θ u d) := by
  classical
  have key : ∀ T : Finset PairData, T ⊆ S → IsOpen (⋂ d ∈ T, Opp c θ u d) ∧ IsPreconnected (⋂ d ∈ T, Opp c θ u d) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simpa using isPreconnected_univ
    | insert e T he ih =>
      intro hT
      obtain ⟨i1, i2⟩ := ih fun d hd => hT (Finset.mem_insert_of_mem hd)
      have heS := hT (Finset.mem_insert_self e T)
      obtain ⟨o1, o2⟩ := C.isOpen_opp H heS u
      rw [Finset.set_biInter_insert]
      refine ⟨o1.inter i1, isPreconnected_inter_of_union_eq_univ o1 i1 o2 i2 (eq_univ_of_forall fun x => ?_)⟩
      by_cases hx : x ∈ Opp c θ u e
      · exact Or.inl hx
      · exact Or.inr (mem_iInter₂.2 fun d hd => C.mem_opp_of_not_mem H (hT (Finset.mem_insert_of_mem hd)) heS
          (fun h => he (h ▸ hd)) hW hx)
  exact (key S subset_rfl).2

lemma isOpen_inter (u : List ℤ) : IsOpen (⋂ d ∈ S, Opp c θ u d) :=
  isOpen_biInter_finset fun _ hd => (C.isOpen_opp H hd u).1

/-- The pull-backs of the rays of the centre by suffixes of `W` are periodic, so they are not `θ`. -/
lemma theta_ne {d : PairData} (hd : d ∈ S) {u u' : List ℤ} (hW : W = u' ++ u) (m : ℤ) : θ + m ≠ G θ u d.hi := fun e => by
  obtain ⟨l, hl⟩ := C.fix
  have p2 := suffix_periodic hW (hl d hd).2 (C.per_lo hd).2
  exact H.prep.not_same C.len p2 (by rw [← e]; exact (cong_add_int _ _).same)

/-- One of the pairs contains `θ`. -/
lemma theta_mem {u u' : List ℤ} (hW : W = u' ++ u) : ∃ d ∈ S, ∃ m : ℤ, G θ u d.A < θ + m ∧ θ + m < G θ u d.B := by
  obtain ⟨d, hd, m, h1, h2⟩ := C.cover u u' hW
  obtain ⟨a1, a2, a3, a4⟩ := C.lt d hd
  refine ⟨d, hd, m, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    exact (G_affine a1.le (fun n m => (C.gap d hd n m).1) u).2 m ⟨h1, hcon⟩
  · by_contra hcon
    push Not at hcon
    exact (G_affine_right a3.le (fun n m => (C.gap d hd n m).2) u fun v v' e =>
      C.theta_ne H hd (u' := u' ++ v') (by rw [hW, e, List.append_assoc])).2 m ⟨hcon, h2⟩

/-! ## One step -/

/-- **`f_c` maps the region of `b :: u` bijectively onto the region of `u`.** -/
theorem bij_step {b : ℤ} {u u' : List ℤ} (hW : W = u' ++ b :: u) : InjOn (fc c) (⋂ d ∈ S, Opp c θ (b :: u) d) ∧
    fc c '' (⋂ d ∈ S, Opp c θ (b :: u) d) = ⋂ d ∈ S, Opp c θ u d ∧ (0 : ℂ) ∉ ⋂ d ∈ S, Opp c θ (b :: u) d := by
  have hc := H.mem
  have hψ := isInvBottcher_psiU hc
  have hWu : W = (u' ++ [b]) ++ u := by rw [hW]; simp
  -- the pair that contains `θ`
  obtain ⟨d₀, hd₀, m₀, g₁, g₂⟩ := C.theta_mem H hWu
  obtain ⟨w₁, w₂⟩ := C.width hd₀ u
  have fA : ⌊G θ u d₀.A - θ⌋ = m₀ - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  have fB : ⌊G θ u d₀.B - θ⌋ = m₀ := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  -- the images of the landing points
  have hland : ∀ d ∈ S, fc c (lp c (G θ (b :: u) d.A)) = lp c (G θ u d.A) := fun d hd => by
    have h1 := tendsto_dynRay_double hc (C.lands_pair H hd (b :: u)).1
    exact (Lands.lp_eq (Lands.cong h1 ⟨_, two_mul_gb _ _⟩)).symm
  -- the critical pair
  have eA₀ : 2 * (G θ (b :: u) d₀.A + 1) = G θ u d₀.A + 1 + ((m₀ + b : ℤ) : ℝ) := by
    simp only [G]; rw [mul_add, two_mul_gb, fA]; push_cast; ring
  have eB₀ : 2 * G θ (b :: u) d₀.B = G θ u d₀.B + ((m₀ + b : ℤ) : ℝ) := by simp only [G]; rw [two_mul_gb, fB]
  obtain ⟨w₁', w₂'⟩ := C.width hd₀ (b :: u)
  obtain ⟨l₁, l₂⟩ := C.lands_pair H hd₀ (b :: u)
  have t₂ := tendsto_extRay_of_dynRay l₂
  have t₁ := tendsto_extRay_of_dynRay l₁.add_one
  have hhalf : G θ (b :: u) d₀.A + 1 < G θ (b :: u) d₀.B + 1 / 2 := by linarith
  have himg₀ : fc c '' Opp c θ (b :: u) d₀ = Opp c θ u d₀ := by
    have h1 := image_fc_ptSide hψ hc w₂' hhalf t₂ t₁
    rw [hland d₀ hd₀, eA₀, eB₀] at h1
    exact h1.trans (sideSet_add_int _ _ _ _)
  have hinj₀ : InjOn (fc c) (Opp c θ (b :: u) d₀) := injOn_fc_ptSide hψ hc hhalf t₂ t₁
  -- the other pairs
  have hoth : ∀ d ∈ S, d ≠ d₀ → ∃ i : ℤ, 2 * G θ (b :: u) d.A = G θ u d.A + i ∧ 2 * G θ (b :: u) d.B = G θ u d.B + i := by
    intro d hd hne
    obtain ⟨m, m1, m2⟩ := C.position hd₀ hd hne u
    obtain ⟨v₁, v₂⟩ := C.width hd u
    have hf : ⌊G θ u d.B - θ⌋ = ⌊G θ u d.A - θ⌋ := by
      refine le_antisymm ?_ (Int.floor_mono (by linarith))
      by_contra hcon
      push Not at hcon
      have h1 : (⌊G θ u d.A - θ⌋ : ℝ) + 1 ≤ ⌊G θ u d.B - θ⌋ := by exact_mod_cast hcon
      have h2 := Int.lt_floor_add_one (G θ u d.A - θ)
      have h3 := Int.floor_le (G θ u d.B - θ)
      have q1 : ((0 : ℤ) : ℝ) < ((⌊G θ u d.B - θ⌋ + m - m₀ : ℤ) : ℝ) := by push_cast; linarith
      have q2 : ((⌊G θ u d.B - θ⌋ + m - m₀ : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 q1
      have := Int.cast_lt.1 q2
      omega
    exact ⟨⌊G θ u d.A - θ⌋ + b, by simp only [G]; rw [two_mul_gb], by simp only [G]; rw [two_mul_gb, hf]⟩
  -- points off the side of `d` are mapped off its image, and conversely
  have hback : ∀ d ∈ S, d ≠ d₀ → ∀ x, x ∉ Opp c θ (b :: u) d → fc c x ∉ Opp c θ u d := by
    intro d hd hne x hx
    obtain ⟨i, i1, i2⟩ := hoth d hd hne
    obtain ⟨v₁, v₂⟩ := C.width hd u
    obtain ⟨n₁, n₂⟩ := C.lands_pair H hd (b :: u)
    refine (C.not_mem_opp H hd u).2 ?_
    rcases (C.not_mem_opp H hd (b :: u)).1 hx with h | h
    · refine Or.inl ?_
      have h1 := fc_mem_rayGraph hψ h
      rwa [hland d hd, i1, i2, rayGraph_add_int] at h1
    · refine Or.inr ?_
      have h1 := PtSide.map_fc hψ hc (by linarith) (tendsto_extRay_of_dynRay n₁) (tendsto_extRay_of_dynRay n₂) h
      rw [hland d hd, i1, i2] at h1
      rw [← sideSet_add_int _ _ _ i]; exact h1
  have hforw : ∀ d ∈ S, d ≠ d₀ → ∀ x, fc c x ∉ Opp c θ u d → ∃ y, fc c y = fc c x ∧ y ∉ Opp c θ (b :: u) d := by
    intro d hd hne x hx
    obtain ⟨i, i1, i2⟩ := hoth d hd hne
    obtain ⟨v₁, v₂⟩ := C.width hd u
    obtain ⟨v₁', v₂'⟩ := C.width hd (b :: u)
    obtain ⟨n₁, n₂⟩ := C.lands_pair H hd (b :: u)
    rcases (C.not_mem_opp H hd u).1 hx with h | h
    · rw [← rayGraph_add_int _ _ _ _ i, ← i1, ← i2, ← hland d hd] at h
      rcases mem_or_neg_mem_rayGraph_of_fc hψ h with h | h
      · exact ⟨x, rfl, (C.not_mem_opp H hd _).2 (Or.inl h)⟩
      · exact ⟨-x, fc_neg _ _, (C.not_mem_opp H hd _).2 (Or.inl h)⟩
    · have h1 := image_fc_ptSide hψ hc v₁' (by linarith) (tendsto_extRay_of_dynRay n₁) (tendsto_extRay_of_dynRay n₂)
      rw [hland d hd, i1, i2] at h1
      have h2 : fc c x ∈ sideSet c (G θ u d.A + i) (G θ u d.B + i) (lp c (G θ u d.A)) := by rw [sideSet_add_int]; exact h
      obtain ⟨y, hy, e⟩ := h1.symm.subset h2
      exact ⟨y, e, (C.not_mem_opp H hd _).2 (Or.inr hy)⟩
  have hsub : (⋂ d ∈ S, Opp c θ (b :: u) d) ⊆ Opp c θ (b :: u) d₀ := fun x hx => mem_iInter₂.1 hx d₀ hd₀
  refine ⟨hinj₀.mono hsub, ?_, fun h0 => ?_⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine mem_iInter₂.2 fun d hd => ?_
      by_cases hne : d = d₀
      · subst hne; rw [← himg₀]; exact mem_image_of_mem _ (hsub hx)
      · by_contra hcon
        obtain ⟨y, hy, hyn⟩ := hforw d hd hne x hcon
        have h1 := C.mem_opp_of_not_mem H hd₀ hd hne hW hyn
        rw [hinj₀ h1 (hsub hx) hy] at hyn
        exact hyn (mem_iInter₂.1 hx d hd)
    · intro hz
      have h1 := mem_iInter₂.1 hz d₀ hd₀
      rw [← himg₀] at h1
      obtain ⟨x, hx, rfl⟩ := h1
      refine ⟨x, mem_iInter₂.2 fun d hd => ?_, rfl⟩
      by_cases hne : d = d₀
      · subst hne; exact hx
      · by_contra hcon
        exact hback d hd hne x hcon (mem_iInter₂.1 hz d hd)
  · exact PtSide.not_neg_of_lt hψ hc hhalf t₂ t₁ (hsub h0) (by rw [neg_zero]; exact hsub h0)

/-- **The iterate `f_c^|u|` on the region of `u`.** -/
theorem bij_iterate {u u' : List ℤ} (hW : W = u' ++ u) : InjOn ((fc c)^[u.length]) (⋂ d ∈ S, Opp c θ u d) ∧
    (fc c)^[u.length] '' (⋂ d ∈ S, Opp c θ u d) = ⋂ d ∈ S, Opp c θ [] d ∧
      ∀ x ∈ ⋂ d ∈ S, Opp c θ u d, ∀ j < u.length, (fc c)^[j] x ≠ 0 := by
  induction u generalizing u' with
  | nil => exact ⟨fun x _ y _ h => h, by simp, fun x _ j hj => by simp at hj⟩
  | cons b u ih =>
    obtain ⟨i1, i2, i3⟩ := ih (u' := u' ++ [b]) (by rw [hW]; simp)
    obtain ⟨s1, s2, s3⟩ := C.bij_step H hW
    have hmap : ∀ x ∈ ⋂ d ∈ S, Opp c θ (b :: u) d, fc c x ∈ ⋂ d ∈ S, Opp c θ u d := fun x hx => by
      rw [← s2]; exact mem_image_of_mem _ hx
    refine ⟨fun x hx y hy h => s1 hx hy (i1 (hmap x hx) (hmap y hy) h), ?_, fun x hx j hj => ?_⟩
    · rw [List.length_cons, Function.iterate_succ, image_comp, s2, i2]
    · cases j with
      | zero => rintro rfl; exact s3 hx
      | succ j => rw [Function.iterate_succ_apply]; exact i3 _ (hmap x hx) j (by simpa using hj)

/-! ## The cell -/

/-- **One cell is enough**: the marked point `η_i` has cells in every neighbourhood, if the pairs of the cell fall on marked points off the
critical orbit. -/
theorem trivialFibre {n i : ℕ} {ηs : ℕ → ℝ} (M : Marked c W.length n ηs) (hi : i < n) (hη : ηs i = η)
    (hfall : ∀ d ∈ S, d.i < n ∧ Cong (2 ^ d.m * d.A) (ηs d.i) ∧ Cong (2 ^ W.length * (2 ^ d.m * d.B)) (2 ^ d.m * d.B) ∧
      ∀ j : ℕ, ¬ Same θ (ηs d.i) (2 ^ j * θ)) : TrivialFibre c W.length n ηs i := by
  classical
  have hc := H.mem
  have hψ := isInvBottcher_psiU hc
  have hWW : W = [] ++ W := rfl
  have hW0 : W = W ++ [] := by simp
  obtain ⟨m, hm⟩ := C.fix
  obtain ⟨dn, hdn⟩ := C.nonempty
  have h2 : (0 : ℝ) < 2 ^ W.length := by positivity
  have h21 : (1 : ℝ) < 2 ^ W.length := one_lt_pow₀ (by norm_num) (by have := C.len; omega)
  have hηper : ∀ d ∈ S, Cong (2 ^ W.length * ηs d.i) (ηs d.i) := fun d hd => M.per _ (hfall d hd).1
  -- the pulled-back angles
  let A' : PairData → ℝ := fun d => d.lo + (d.A - d.lo) / 2 ^ W.length
  let B' : PairData → ℝ := fun d => d.hi + (d.B - d.hi) / 2 ^ W.length
  have eA : ∀ d ∈ S, G θ W d.A = A' d + m := fun d hd => by
    obtain ⟨a1, a2, a3, a4⟩ := C.lt d hd
    rw [(G_affine a1.le (fun n m => (C.gap d hd n m).1) W).1, (hm d hd).1]; simp only [A']; ring
  have eB : ∀ d ∈ S, G θ W d.B = B' d + m := fun d hd => by
    obtain ⟨a1, a2, a3, a4⟩ := C.lt d hd
    rw [(G_affine_right a3.le (fun n m => (C.gap d hd n m).2) W fun v v' e => C.theta_ne H hd e).1, (hm d hd).2]; simp only [B']; ring
  have hord : ∀ d ∈ S, d.lo < A' d ∧ A' d < d.A ∧ d.B < B' d ∧ B' d < d.hi := fun d hd => by
    obtain ⟨a1, a2, a3, a4⟩ := C.lt d hd
    have p1 : 0 < (d.A - d.lo) / 2 ^ W.length := div_pos (by linarith) h2
    have p2 : (d.A - d.lo) / 2 ^ W.length < d.A - d.lo := div_lt_self (by linarith) h21
    have p3 : 0 < (d.hi - d.B) / 2 ^ W.length := div_pos (by linarith) h2
    have p4 : (d.hi - d.B) / 2 ^ W.length < d.hi - d.B := div_lt_self (by linarith) h21
    have p5 : (d.B - d.hi) / 2 ^ W.length = -((d.hi - d.B) / 2 ^ W.length) := by rw [← neg_div]; ring
    simp only [A', B', p5]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hlpA : ∀ d ∈ S, lp c (A' d) = lp c (G θ W d.A) := fun d hd =>
    ((C.lands_pair H hd W).1.cong (by rw [eA d hd]; exact cong_add_int _ _)).lp_eq
  have lA : ∀ d ∈ S, Lands c (A' d) (lp c (A' d)) ∧ Lands c (B' d) (lp c (A' d)) := fun d hd => by
    rw [hlpA d hd]
    exact ⟨(C.lands_pair H hd W).1.cong (by rw [eA d hd]; exact cong_add_int _ _),
      (C.lands_pair H hd W).2.cong (by rw [eB d hd]; exact cong_add_int _ _)⟩
  -- the centre
  have lζ : ∀ d ∈ S, Lands c d.lo (lp c (ηs i)) ∧ Lands c d.hi (lp c (ηs i)) := fun d hd => by
    rw [hη]
    obtain ⟨p1, p2⟩ := C.per_lo hd
    rw [← H.landing_eq_periodic C.len C.per p1 (C.same d hd).1.symm]
    refine ⟨(H.landing_rep C.len p1).1, ?_⟩
    rw [← H.landing_eq_periodic C.len p1 p2 ((C.same d hd).1.trans (C.same d hd).2.symm)]
    exact (H.landing_rep C.len p2).1
  have hne : ∀ d ∈ S, lp c (A' d) ≠ lp c (ηs i) := fun d hd => by
    rw [hlpA d hd, ← (lζ d hd).1.lp_eq, ← (((lζ d hd).1).cong (y := G θ W d.lo) (by rw [(hm d hd).1]; exact (cong_add_int _ _).symm)).lp_eq.trans
      (lζ d hd).1.lp_eq.symm]
    exact C.center_ne H hd hWW
  -- the pulled-back pairs fall on marked points
  have cA : ∀ d ∈ S, Cong (2 ^ (d.m + W.length) * A' d) (2 ^ d.m * d.A) := fun d hd => by
    have h1 := ((cong_add_int (A' d) m).mul_pow W.length).symm
    rw [← eA d hd] at h1
    have h2 := (h1.trans (pow_G W d.A)).mul_pow d.m
    rwa [← mul_assoc, ← pow_add] at h2
  have cB : ∀ d ∈ S, Cong (2 ^ (d.m + W.length) * B' d) (2 ^ d.m * d.B) := fun d hd => by
    have h1 := ((cong_add_int (B' d) m).mul_pow W.length).symm
    rw [← eB d hd] at h1
    have h2 := (h1.trans (pow_G W d.B)).mul_pow d.m
    rwa [← mul_assoc, ← pow_add] at h2
  let e : PairData → PairData := fun d => ⟨d.lo, A' d, B' d, d.hi, d.m + W.length, d.i⟩
  have hcell : Cell c W.length n (fun i => lp c (ηs i)) (lp c (ηs i)) (S.image e) := by
    refine ⟨C.nonempty.image e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
      obtain ⟨o1, o2, o3, o4⟩ := hord d hd
      obtain ⟨a1, a2, a3, a4⟩ := C.lt d hd
      obtain ⟨p1, p2⟩ := C.per_lo hd
      obtain ⟨-, f2, f3, -⟩ := hfall d hd
      refine ⟨o1, by show A' d < B' d; linarith, o4, a4, p1, p2, ?_, ?_⟩
      · have h1 := (cA d hd).trans f2
        exact ((h1.mul_pow W.length).trans (hηper d hd)).trans h1.symm
      · exact (((cB d hd).mul_pow W.length).trans f3).trans (cB d hd).symm
    · intro d₁ h₁ d₂ h₂ j hm1 hm2
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 h₁
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h₂
      obtain ⟨e1, e2⟩ := C.disj d hd f hf j hm1 hm2
      exact ⟨by rw [e1], e2⟩
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
      exact (lζ d hd).1
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
      exact (lζ d hd).2
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
      exact lA d hd
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
      exact hne d hd
    · intro d' hd'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
      obtain ⟨f1, f2, -, f4⟩ := hfall d hd
      have h1 : (fc c)^[d.m + W.length] (lp c (A' d)) = lp c (ηs d.i) :=
        (Lands.lp_eq (((lA d hd).1.iterate hc _).cong ((cA d hd).trans f2))).symm
      exact ⟨f1, h1, H.deriv_ne C.len (hηper d hd) f4 h1⟩
  -- the landing points of a pair and of its pull-back are different
  have hvw : ∀ d ∈ S, lp c d.A ≠ lp c (A' d) := by
    intro d hd e1
    obtain ⟨-, f2, -, f4⟩ := hfall d hd
    have l0 : Lands c d.A (lp c d.A) := (C.lands_pair H hd []).1
    have hmv : (fc c)^[d.m] (lp c d.A) = lp c (ηs d.i) := (Lands.lp_eq ((l0.iterate hc _).cong f2)).symm
    have hn0 : ∀ j, (fc c)^[j] (lp c d.A) ≠ 0 := by
      intro j h0
      rcases lt_or_ge j d.m with h | h
      · exact H.deriv_ne C.len (hηper d hd) f4 hmv ((MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).2 ⟨j, h, h0⟩)
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [add_comm, Function.iterate_add_apply, hmv] at h0
        exact H.periodic_ne C.len (H.landing_rep C.len (hηper d hd)).2.1 l h0
    have hs : Same θ d.A (G θ W d.A) := H.same_of_lands (C.offA hd []).1 (C.offA hd W).1 l0
      (by rw [e1, hlpA d hd]; exact (C.lands_pair H hd W).1) hn0
    have h1 : ∀ j, Starts θ (pw W j) d.A := by
      intro j
      induction j with
      | zero => trivial
      | succ j ih =>
        refine starts_append.2 ⟨hs.symm.starts (starts_G _ _), ?_⟩
        exact ((hs.mul_pow W.length).trans (pow_G W d.A).same).symm.starts ih
    exact C.not_same d hd (same_of_pw C.ne h1 fun j => starts_pw C.start C.per j)
  -- the domain
  obtain ⟨j1, j2, j3⟩ := C.bij_iterate H hWW
  have hVU : (⋂ d ∈ S, Opp c θ W d) ⊆ ⋂ d ∈ S, Opp c θ [] d := by
    intro x hx
    refine mem_iInter₂.2 fun d hd => ?_
    have h1 := mem_iInter₂.1 hx d hd
    obtain ⟨o1, o2, o3, o4⟩ := hord d hd
    obtain ⟨a1, a2, a3, a4⟩ := C.lt d hd
    have h3 : PtSide (psiU c) (B' d) (A' d + 1) (lp c (A' d)) x := by
      unfold Opp at h1
      rw [eA d hd, eB d hd, show A' d + (m : ℝ) + 1 = A' d + 1 + m by ring, sideSet_add_int, ← eA d hd, ← hlpA d hd] at h1
      exact h1
    exact PtSide.mono hψ hc (by simpa [G] using o3) (by simpa [G] using o2) (by simp only [G]; linarith) (tendsto_extRay_of_dynRay (lA d hd).2)
      (tendsto_extRay_of_dynRay (lA d hd).1.add_one) (tendsto_extRay_of_dynRay (C.lands_pair H hd []).1.add_one) h3
  refine TrivialFibre.of_cell M hi C.len hcell (C.isOpen_inter H W) (C.isOpen_inter H []) (C.isPreconnected H hW0) hVU j1 j2
    (fun w hw h0 => ?_) (mem_iInter₂.2 fun d hd => ?_) (M.fix hi) fun x hx => mem_iInter₂.2 fun d hd => ?_
  · obtain ⟨j, hj, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 h0
    exact j3 w hw j hj h0
  · obtain ⟨o1, o2, o3, o4⟩ := hord d hd
    obtain ⟨a1, a2, a3, a4⟩ := C.lt d hd
    have l2 : Lands c (G θ W d.hi) (lp c (ηs i)) := (lζ d hd).2.cong (by rw [(hm d hd).2]; exact (cong_add_int _ _).symm)
    exact hψ.ptSide_of_landing (by linarith [(C.width hd W).1]) (tendsto_extRay_of_dynRay (C.lands_pair H hd W).2)
      (G_strictMono θ W a3) (by rw [← G_add_one]; exact G_strictMono θ W (by linarith)) (tendsto_extRay_of_dynRay l2)
      (by rw [← hlpA d hd]; exact (hne d hd).symm)
  · by_contra hcon
    obtain ⟨o1, o2, o3, o4⟩ := hord d hd
    obtain ⟨a1, a2, a3, a4⟩ := C.lt d hd
    refine (mem_regionK.1 hx).2 (e d) (Finset.mem_image_of_mem e hd) ?_
    show PtSide (psiU c) (A' d) (B' d) (lp c (A' d)) x
    obtain ⟨n1, n2⟩ := C.lands_pair H hd []
    rcases (C.not_mem_opp H hd []).1 hcon with h | h
    · exact hψ.ptSide_of_mem_rayGraph (by linarith) (tendsto_extRay_of_dynRay (lA d hd).1) ⟨by simpa [G] using o2, by simp only [G]; linarith⟩
        ⟨by simp only [G]; linarith, by simpa [G] using o3⟩ (tendsto_extRay_of_dynRay n1) (hvw d hd) h
    · exact PtSide.mono hψ hc (by simpa [G] using o2) (by simpa [G] using o3) (by linarith) (tendsto_extRay_of_dynRay n1)
        (tendsto_extRay_of_dynRay n2) (tendsto_extRay_of_dynRay (lA d hd).2) h

end Land

end SectorCell

end

end MLC.Quadratic
