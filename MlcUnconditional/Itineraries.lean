import Mathlib

/-!
# Many bushes separate two bushes, unless they are in one flower: the combinatorics

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/plans/literature_gaps.md`, "A shorter way through stage 7", point 6. No code of Kurik, no result of Jaswal.

`p` bushes `C_a`, `a : ZMod p`, are permuted by `f : C_a ↦ C_{a + 1}`. The preimage of `C_1` and of one vertical arc at it divides the plane into two *sides*, and `f` is injective on each. The bush `C_a`, `a ≠ 0`, is on the side `s a`; the bush `C_0` is a part of the preimage. An arc from `C_a` to `C_b` with `s a ≠ s b` visits the preimage of `C_1`. This one step determines everything; no tree in the plane is needed.

* `visits s T a b`: the number of pieces into which the islands of the time `T` cut an arc from `C_a` to `C_b`, by recursion over `T`, for any functions `s T : ZMod p → Bool`.
* `TreeDist`: the condition of four points, which characterizes the metrics of trees; `treeDist_visits`: the numbers `visits s T` satisfy it.
* **`TreeDist.nextTo`**: if `C_a` and `C_{a + δ}` are at the distance `1` for all `a`, one says that `δ` is in the *flower*; the flower is a subgroup of `ZMod p`.
* `Separation`: the properties of the numbers `visits` that give the growth.
* **`Separation.linear_growth`**, **`visits_growth`**: if `b - a` is not in the flower of the time `T₀`, then `visits s (h (T₀ + p)) a b ≥ h + 1`, for sides that do not depend on the time (`steady`).
* **`settled_family`**: if one bush has only one corner between the arcs of the system, the corners of the lifted arcs do not depend on the time after `p` lifts. `exists_not_separating` gives this bush.
* `visits_congr`: it is enough that the sides are steady for the bushes that are joined by arcs of the system.
-/

namespace MLC.Tiles

/-! ### Metrics of trees -/

section Tree

variable {p : ℕ}

/-- A metric with values in `ℕ` on the bushes that satisfies the condition of four points. -/
structure TreeDist (d : ZMod p → ZMod p → ℕ) : Prop where
  self : ∀ a, d a a = 0
  pos : ∀ a b, a ≠ b → 1 ≤ d a b
  symm : ∀ a b, d a b = d b a
  four : ∀ u v w x, d u v + d w x ≤ max (d u w + d v x) (d u x + d v w)

namespace TreeDist

variable {d : ZMod p → ZMod p → ℕ} (D : TreeDist d)

include D

lemma triangle (u v x : ZMod p) : d u v ≤ d u x + d x v := by
  have h1 := D.four u v x x
  have h2 := D.self x
  have h3 := D.symm v x
  omega

/-- To be joined off `x` is transitive. -/
lemma off_trans {x u v w : ZMod p} (h : d u v < d u x + d x v) (h' : d v w < d v x + d x w) : d u w < d u x + d x w := by
  have h1 := D.four u w x v
  have h2 := D.symm x v
  have h3 := D.symm w v
  have h4 := D.symm w x
  omega

/-- Two bushes at the distance `1` are joined off every third one. -/
lemma off_of_one {a b x : ZMod p} (h : d a b = 1) (ha : a ≠ x) (hb : x ≠ b) : d a b < d a x + d x b := by
  have h1 := D.pos _ _ ha
  have h2 := D.pos _ _ hb
  omega

/-- **The differences of bushes that are always at the distance `1` form a subgroup.** -/
def nextTo [NeZero p] : AddSubgroup (ZMod p) where
  carrier := {δ | δ = 0 ∨ ∀ a, d a (a + δ) = 1}
  zero_mem' := .inl rfl
  neg_mem' := by
    rintro δ (rfl | h)
    · left; simp
    · right; intro a; have := h (a + -δ); rwa [neg_add_cancel_right, D.symm] at this
  add_mem' := by
    rintro δ ε (rfl | h) (rfl | h')
    · left; simp
    · right; simpa using h'
    · right; simpa using h
    by_cases h0 : δ + ε = 0
    · exact .inl h0
    by_cases hδ : δ = 0
    · right; simpa [hδ] using h'
    by_cases hε : ε = 0
    · right; simpa [hε] using h
    right
    intro a
    have h1 := h a
    have h2 := h' (a + δ)
    rw [add_assoc] at h2
    have n0 := D.pos a (a + (δ + ε)) fun e => h0 (by simpa using e.symm)
    suffices hoff : d a (a + (δ + ε)) < d a (a + δ) + d (a + δ) (a + (δ + ε)) by omega
    by_cases hδε : δ = ε
    · -- go round the orbit of `δ`
      subst hδε
      have key : ∀ k : ℕ, 2 ≤ k → k ≤ addOrderOf δ → d (a + (δ + δ)) (a + k • δ) < d (a + (δ + δ)) (a + δ) + d (a + δ) (a + k • δ) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => intro _; rw [two_nsmul, D.self]; have := D.pos (a + (δ + δ)) (a + δ) fun e => hδ (by simpa using e); omega
        | succ k hk ih =>
          intro hk'
          have h3 := h (a + k • δ)
          rw [add_assoc, ← succ_nsmul] at h3
          have hne : ∀ m : ℕ, 2 ≤ m → m ≤ addOrderOf δ → a + δ ≠ a + m • δ := fun m hm hm' e => by
            have e1 : (m - 1) • δ = 0 := by
              have e2 : δ = m • δ := by simpa using e
              have e3 : m • δ = (m - 1) • δ + δ := by rw [← succ_nsmul]; congr 1; omega
              rw [e3] at e2; simpa using e2.symm
            have := addOrderOf_le_of_nsmul_eq_zero (by omega) e1
            omega
          exact D.off_trans (ih (by omega)) (D.off_of_one h3 (hne k hk (by omega)).symm (hne (k + 1) (by omega) hk'))
      have hpos : 0 < addOrderOf δ := addOrderOf_pos δ
      have h2' : 2 ≤ addOrderOf δ := by
        by_contra hlt
        have : addOrderOf δ = 1 := by omega
        exact hδ (AddMonoid.addOrderOf_eq_one_iff.1 this)
      have h3 := key _ h2' le_rfl
      rw [addOrderOf_nsmul_eq_zero, add_zero] at h3
      rw [D.symm a, D.symm a, D.symm (a + δ) (a + (δ + δ))]
      omega
    · -- the parallelogram
      have h3 := h' a
      have h4 := h (a + ε)
      rw [add_assoc, add_comm ε δ] at h4
      have m1 : a ≠ a + δ := fun e => hδ (by simpa using e.symm)
      have m2 : a + δ ≠ a + ε := fun e => hδε (by simpa using e)
      have m3 : a + δ ≠ a + (δ + ε) := fun e => hε (by simpa using e)
      exact D.off_trans (D.off_of_one h3 m1 m2) (D.off_of_one h4 m2.symm m3)

omit D in
lemma mem_nextTo [NeZero p] {D : TreeDist d} {δ : ZMod p} : δ ∈ D.nextTo ↔ δ = 0 ∨ ∀ a, d a (a + δ) = 1 := Iff.rfl

end TreeDist

end Tree

/-! ### The growth -/

variable {p : ℕ}

/-- The numbers `X T a b`, one more than the number of islands of the time `T` that separate `C_a` from `C_b` for the arcs of the system. `G` is the subgroup of the differences of bushes that touch a common tile at the time `T₀`.
* `shift`: an iterate maps the picture for `(a, b)` at the time `T + 1` to that for `(a + 1, b + 1)` at the time `T`.
* `split`: a difference that is not in `G` has a pair `(y, y + δ)` that is separated at the time `T₀`; `i` are the labels of the islands on the way, and between two of them there is at a later time what there is between the bushes with these labels. -/
structure Separation (G : AddSubgroup (ZMod p)) (T₀ : ℕ) (X : ℕ → ZMod p → ZMod p → ℕ) : Prop where
  one_le : ∀ T a b, a ≠ b → 1 ≤ X T a b
  mono : ∀ a b, Monotone fun T => X T a b
  shift : ∀ T a b, X T (a + 1) (b + 1) ≤ X (T + 1) a b
  split : ∀ δ ∉ G, ∃ (y : ZMod p) (m : ℕ) (i : ℕ → ZMod p), 2 ≤ m ∧ i 0 = y + T₀ ∧ i m = y + δ + T₀ ∧ (∀ k < m, i k ≠ i (k + 1)) ∧ ∀ T, ∑ k ∈ Finset.range m, X T (i k) (i (k + 1)) ≤ X (T₀ + T) y (y + δ)

namespace Separation

variable {G : AddSubgroup (ZMod p)} {T₀ : ℕ} {X : ℕ → ZMod p → ZMod p → ℕ}

lemma shift_iter (S : Separation G T₀ X) (T r : ℕ) (a b : ZMod p) : X T (a + r) (b + r) ≤ X (T + r) a b := by
  induction r generalizing a b with
  | zero => simp
  | succ r ih =>
    have h1 := ih (a + 1) (b + 1)
    have e : ∀ x : ZMod p, x + 1 + (r : ZMod p) = x + ((r + 1 : ℕ) : ZMod p) := fun x => by push_cast; ring
    rw [e, e] at h1
    exact h1.trans (S.shift (T + r) a b)

/-- **Linear growth.** Two bushes whose difference is not in `G` are separated by at least `h` islands at the time `h (T₀ + p)`. -/
theorem linear_growth [NeZero p] (S : Separation G T₀ X) (h : ℕ) : ∀ a b : ZMod p, b - a ∉ G → h + 1 ≤ X (h * (T₀ + p)) a b := by
  induction h with
  | zero => intro a b hab; exact S.one_le _ _ _ fun e => hab (by rw [e, sub_self]; exact G.zero_mem)
  | succ h ih =>
    intro a b hab
    set δ := b - a with hδ
    obtain ⟨y, m, i, hm, i0, im, hne, hsum⟩ := S.split δ hab
    -- one of the steps is not in `G`
    obtain ⟨k, hk, hkG⟩ : ∃ k < m, i (k + 1) - i k ∉ G := by
      by_contra hno
      push Not at hno
      apply hab
      have h1 := Finset.sum_range_sub i m
      have h2 : ∑ k ∈ Finset.range m, (i (k + 1) - i k) ∈ G := G.sum_mem fun k hk => hno k (Finset.mem_range.1 hk)
      rw [h1, im, i0] at h2
      simpa using h2
    -- it grows by induction, and there is another step
    have h3 : h + 2 ≤ ∑ k ∈ Finset.range m, X (h * (T₀ + p)) (i k) (i (k + 1)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hk)]
      have h4 := ih _ _ hkG
      have h5 : 1 ≤ ∑ k ∈ (Finset.range m).erase k, X (h * (T₀ + p)) (i k) (i (k + 1)) := by
        obtain ⟨k', hk', hkk⟩ : ∃ k' < m, k' ≠ k := by
          by_cases h0 : k = 0
          · exact ⟨1, by omega, by omega⟩
          · exact ⟨0, by omega, fun e => h0 e.symm⟩
        exact (S.one_le _ _ _ (hne k' hk')).trans (Finset.single_le_sum (f := fun k => X (h * (T₀ + p)) (i k) (i (k + 1))) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.2 ⟨hkk, Finset.mem_range.2 hk'⟩))
      omega
    -- from the pair at `y` to the given pair
    have h6 := h3.trans (hsum _)
    set r := (y - a).val with hr
    have hrp : r ≤ p := (ZMod.val_lt _).le
    have e1 : a + (r : ZMod p) = y := by rw [hr, ZMod.natCast_zmod_val]; ring
    have e2 : b + (r : ZMod p) = y + δ := by rw [hr, ZMod.natCast_zmod_val, hδ]; ring
    have h7 := S.shift_iter (T₀ + h * (T₀ + p)) r a b
    rw [e1, e2] at h7
    refine (h6.trans h7).trans (S.mono a b ?_)
    have : (h + 1) * (T₀ + p) = h * (T₀ + p) + (T₀ + p) := by ring
    omega

end Separation

/-! ### The numbers of pieces -/

/-- The number of pieces into which the islands of the time `T` cut an arc from `C_a` to `C_b`. If `C_a` and `C_b` are on different sides, the arc visits the preimage of `C_1`; its image consists of an arc from `C_{a + 1}` to `C_1` and one from `C_1` to `C_{b + 1}`. Otherwise the image goes from `C_{a + 1}` to `C_{b + 1}`. The sides `s T` may depend on the time `T` that is left. -/
def visits (s : ℕ → ZMod p → Bool) : ℕ → ZMod p → ZMod p → ℕ
  | 0, a, b => if a = b then 0 else 1
  | T + 1, a, b => if a ≠ 0 ∧ b ≠ 0 ∧ s T a ≠ s T b then visits s T (a + 1) 1 + visits s T 1 (b + 1) else visits s T (a + 1) (b + 1)

variable (s : ℕ → ZMod p → Bool)

/-- **The numbers of pieces are the distances in a tree.** -/
theorem treeDist_visits (T : ℕ) : TreeDist (visits s T) := by
  induction T with
  | zero =>
    refine ⟨fun a => by simp [visits], fun a b h => by simp [visits, h], fun a b => by simp [visits, eq_comm], fun u v w x => ?_⟩
    simp only [visits]
    split_ifs <;> simp_all
  | succ T ih =>
    have hself : ∀ a, visits s (T + 1) a a = 0 := fun a => by simp [visits, ih.self]
    refine ⟨hself, fun a b h => ?_, fun a b => ?_, fun u v w x => ?_⟩
    · have h1 := ih.pos (a + 1) (b + 1) (by simpa using h)
      simp only [visits]
      split_ifs with hs
      · have := ih.pos (a + 1) 1 (by simpa using hs.1); omega
      · exact h1
    · simp only [visits]
      have h1 := ih.symm (a + 1) (b + 1)
      have h2 := ih.symm (a + 1) 1
      have h3 := ih.symm (b + 1) 1
      split_ifs <;> first | omega | (exfalso; simp_all)
    · -- the bush `C_0` can be put on any side
      have o : ∀ a, visits s T 1 a = visits s T a 1 := fun a => ih.symm _ _
      have e : ∀ a b : ZMod p, visits s (T + 1) a b = if s T a ≠ s T b then visits s T (a + 1) 1 + visits s T (b + 1) 1 else visits s T (a + 1) (b + 1) := fun a b => by
        simp only [visits, o (b + 1)]
        by_cases ha : a = 0
        · simp [ha, o, ih.self]
        by_cases hb : b = 0
        · simp [hb, ih.self]
        simp [ha, hb]
      have f0 := ih.four (u + 1) (v + 1) (w + 1) (x + 1)
      have f1 := ih.four 1 (v + 1) (w + 1) (x + 1)
      have f2 := ih.four 1 (u + 1) (w + 1) (x + 1)
      have f3 := ih.four 1 (x + 1) (u + 1) (v + 1)
      have f4 := ih.four 1 (w + 1) (u + 1) (v + 1)
      have t1 := ih.triangle (u + 1) (v + 1) 1
      have t2 := ih.triangle (w + 1) (x + 1) 1
      simp only [o] at f1 f2 f3 f4 t1 t2
      have c1 := ih.symm (u + 1) (w + 1)
      have c2 := ih.symm (v + 1) (x + 1)
      have c3 := ih.symm (u + 1) (x + 1)
      have c4 := ih.symm (v + 1) (w + 1)
      simp only [e]
      generalize s T u = su, s T v = sv, s T w = sw, s T x = sx
      cases su <;> cases sv <;> cases sw <;> cases sx <;> simp only [ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true, ite_true, ite_false] <;> omega

/-- Sides that are the same at all times. -/
abbrev steady (s : ZMod p → Bool) : ℕ → ZMod p → Bool := fun _ => s

/-- **Sides that are steady only within the cosets of a subgroup.** `H` consists of the differences of bushes that are joined by arcs of the system. Bushes of one coset are on different sides only if they are in `H` itself, and then always or never. The two sides may be exchanged at any time. -/
theorem visits_congr {s : ℕ → ZMod p → Bool} {s₀ : ZMod p → Bool} {H : AddSubgroup (ZMod p)} (h : ∀ T a b, a - b ∈ H → a ≠ 0 → b ≠ 0 → (s T a = s T b ↔ s₀ a = s₀ b))
    (h0 : ∀ a b, a - b ∈ H → a ≠ 0 → b ≠ 0 → s₀ a ≠ s₀ b → a ∈ H) (T : ℕ) (a b : ZMod p) (hab : a - b ∈ H) : visits s T a b = visits (steady s₀) T a b := by
  induction T generalizing a b with
  | zero => rfl
  | succ T ih =>
    have e : (a ≠ 0 ∧ b ≠ 0 ∧ s T a ≠ s T b) ↔ (a ≠ 0 ∧ b ≠ 0 ∧ steady s₀ T a ≠ steady s₀ T b) :=
      and_congr_right fun ha => and_congr_right fun hb => not_congr (h T a b hab ha hb)
    rw [visits, visits]
    by_cases hs : a ≠ 0 ∧ b ≠ 0 ∧ s T a ≠ s T b
    · have hs' := e.1 hs
      have hH := h0 a b hab hs.1 hs.2.1 hs'.2.2
      have hH' : b ∈ H := by simpa using H.sub_mem hH hab
      rw [ite_eq_left hs, ite_eq_left hs', ih _ _ (by simpa using hH), ih _ _ (by simpa using H.neg_mem hH')]
    · rw [ite_eq_right hs, ite_eq_right (mt e.2 hs), ih _ _ (by simpa using hab)]

variable (s : ZMod p → Bool)

lemma visits_mono (a b : ZMod p) : Monotone fun T => visits (steady s) T a b := by
  refine monotone_nat_of_le_succ fun T => ?_
  induction T generalizing a b with
  | zero =>
    by_cases h : a = b
    · simp [visits, h]
    · have := (treeDist_visits (steady s) 1).pos a b h
      simpa [visits, h] using this
  | succ T ih =>
    have h1 := ih (a + 1) 1
    have h2 := ih 1 (b + 1)
    have h3 := ih (a + 1) (b + 1)
    rw [visits, visits.eq_def (steady s) (T + 1 + 1)]
    dsimp only at h1 h2 h3 ⊢
    split_ifs <;> omega

lemma visits_shift (T : ℕ) (a b : ZMod p) : visits (steady s) T (a + 1) (b + 1) ≤ visits (steady s) (T + 1) a b := by
  have h := (treeDist_visits (steady s) T).triangle (a + 1) (b + 1) 1
  rw [visits]
  split_ifs <;> omega

/-- **The itinerary of the pieces**: the labels of the islands on the way from `C_a` to `C_b`; at a later time each piece is cut as an arc between the bushes with these labels. -/
theorem exists_itinerary (T₀ : ℕ) (a b : ZMod p) (hab : a ≠ b) : ∃ i : ℕ → ZMod p, i 0 = a + T₀ ∧ i (visits (steady s) T₀ a b) = b + T₀ ∧ (∀ k < visits (steady s) T₀ a b, i k ≠ i (k + 1)) ∧
    ∀ T, ∑ k ∈ Finset.range (visits (steady s) T₀ a b), visits (steady s) T (i k) (i (k + 1)) = visits (steady s) (T₀ + T) a b := by
  induction T₀ generalizing a b with
  | zero => exact ⟨fun k => if k = 0 then a else b, by simp, by simp [visits, hab], by simp [visits, hab], fun T => by simp [visits, hab]⟩
  | succ T₀ ih =>
    have ec : ∀ x : ZMod p, x + 1 + (T₀ : ZMod p) = x + ((T₀ + 1 : ℕ) : ZMod p) := fun x => by push_cast; ring
    have et : ∀ T, T₀ + 1 + T = (T₀ + T) + 1 := fun T => by omega
    by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ s a ≠ s b
    · obtain ⟨i, i0, im, hi, hs⟩ := ih (a + 1) 1 (by simpa using h.1)
      obtain ⟨j, j0, jm, hj, hs'⟩ := ih 1 (b + 1) (fun e => h.2.1 (by simpa using e.symm))
      have ev : ∀ T, visits (steady s) (T + 1) a b = visits (steady s) T (a + 1) 1 + visits (steady s) T 1 (b + 1) := fun T => by rw [visits, ite_eq_left h]
      rw [ev]
      set m := visits (steady s) T₀ (a + 1) 1
      set n := visits (steady s) T₀ 1 (b + 1) with hn
      have hij : i m = j 0 := im.trans j0.symm
      have hl : ∀ k ≤ m, (fun k => if k ≤ m then i k else j (k - m)) k = i k := fun k hk => by simp [hk]
      have hr : ∀ k, (fun k => if k ≤ m then i k else j (k - m)) (m + k) = j k := fun k => by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [hij]
        · simp [show ¬ m + k ≤ m by omega]
      refine ⟨fun k => if k ≤ m then i k else j (k - m), ?_, ?_, fun k hk => ?_, fun T => ?_⟩
      · rw [hl 0 (Nat.zero_le _), i0, ec]
      · rw [hr, jm, ec]
      · rcases lt_or_ge k m with h1 | h1
        · rw [hl k h1.le, hl (k + 1) h1]; exact hi k h1
        · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h1
          rw [hr, add_assoc, hr]; exact hj l (by omega)
      · rw [Finset.sum_range_add, et, ev, ← hs, ← hs']
        refine congrArg₂ _ (Finset.sum_congr rfl fun k hk => ?_) (Finset.sum_congr rfl fun k _ => ?_)
        · have hk' := Finset.mem_range.1 hk
          rw [hl k hk'.le, hl (k + 1) hk']
        · rw [hr, add_assoc, hr]
    · obtain ⟨i, i0, im, hi, hs⟩ := ih (a + 1) (b + 1) (by simpa using hab)
      have ev : ∀ T, visits (steady s) (T + 1) a b = visits (steady s) T (a + 1) (b + 1) := fun T => by rw [visits, ite_eq_right h]
      rw [ev]
      exact ⟨i, by rw [i0, ec], by rw [im, ec], hi, fun T => by rw [et, ev, hs]⟩

/-- **The numbers of pieces have the properties that give the growth.** -/
theorem separation_visits [NeZero p] (T₀ : ℕ) : Separation (treeDist_visits (steady s) T₀).nextTo T₀ (visits (steady s)) where
  one_le T := (treeDist_visits (steady s) T).pos
  mono := visits_mono s
  shift := visits_shift s
  split δ hδ := by
    rw [TreeDist.mem_nextTo] at hδ
    push Not at hδ
    obtain ⟨h0, y, hy⟩ := hδ
    have hne : y ≠ y + δ := fun e => h0 (by simpa using e.symm)
    obtain ⟨i, i0, im, hi, hs⟩ := exists_itinerary s T₀ y (y + δ) hne
    have := (treeDist_visits (steady s) T₀).pos _ _ hne
    exact ⟨y, _, i, by omega, i0, im, hi, fun T => (hs T).le⟩

/-- **Linear growth of the number of pieces**, for every function `s`: two bushes whose difference is not in the flower of the time `T₀` are at least at the distance `h + 1` at the time `h (T₀ + p)`. -/
theorem visits_growth [NeZero p] (T₀ h : ℕ) (a b : ZMod p) (hab : b - a ∉ (treeDist_visits (steady s) T₀).nextTo) : h + 1 ≤ visits (steady s) (h * (T₀ + p)) a b := (separation_visits s T₀).linear_growth h a b hab

/-! ### The place of the arc at a bush -/

/-- **Some bush does not separate the others.** Let the bushes be the vertices of a finite connected graph, for instance one with an edge for every class of arcs of the system. Then all others are joined off one of them. -/
theorem exists_not_separating {V : Type*} [Finite V] {A : SimpleGraph V} (hA : A.Connected) : ∃ b, ∀ x y, x ≠ b → y ≠ b → ∃ q : A.Walk x y, b ∉ q.support := by
  obtain ⟨b, hb⟩ := hA.exists_preconnected_induce_compl_singleton_of_finite
  refine ⟨b, fun x y hx hy => ?_⟩
  obtain ⟨q⟩ := hb ⟨x, hx⟩ ⟨y, hy⟩
  set F : A.induce ({b}ᶜ : Set V) →g A := (SimpleGraph.Embedding.induce _).toHom
  have h1 := SimpleGraph.Walk.support_map F q
  refine ⟨q.map F, fun h => ?_⟩
  have h2 : b ∈ q.support.map F := by rw [← h1]; exact h
  obtain ⟨z, _, hz⟩ := List.mem_map.1 h2
  exact z.2 hz

section Settled

variable [NeZero p] {K : Type*} {base : K → ZMod p} {φ : K → K} (hφ : ∀ κ, base (φ κ) = base κ - 1)

include hφ

omit [NeZero p] in
lemma base_iterate (r : ℕ) (κ : K) : base (φ^[r] κ) = base κ - r := by
  induction r generalizing κ with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply, ih, hφ]; push_cast; ring

/-- **After `p` lifts the place of the arc is determined.** `K` is the set of the places (*corners*) at the bushes where a vertical arc can start; the lift `φ` leads from the bush `C_a` to `C_{a - 1}`. If one bush has only one corner, then the corner after at least `p` lifts depends only on the bush. -/
theorem settled {b : ZMod p} (hb : ∀ κ κ', base κ = b → base κ' = b → κ = κ') {n : ℕ} (hn : p ≤ n) {κ κ' : K} (h : base κ = base κ') : φ^[n] κ = φ^[n] κ' := by
  set r := (base κ - b).val with hr
  have hrn : r ≤ n := (ZMod.val_lt _).le.trans hn
  have e : (r : ZMod p) = base κ - b := by rw [hr, ZMod.natCast_zmod_val]
  have h1 : φ^[r] κ = φ^[r] κ' := hb _ _ (by rw [base_iterate hφ, e]; ring) (by rw [base_iterate hφ, ← h, e]; ring)
  rw [← Nat.sub_add_cancel hrn, Function.iterate_add_apply, Function.iterate_add_apply, h1]

/-- **The arcs that are used at the times `k ≥ p` start at one corner.** `v a` is the arc at the bush `C_a`, and its lift by `f^k` for `a = c + k` is an arc at `C_c`. -/
theorem settled_family {b : ZMod p} (hb : ∀ κ κ', base κ = b → base κ' = b → κ = κ') {v : ZMod p → K} (hv : ∀ a, base (v a) = a) (c : ZMod p) {k k' : ℕ} (hk : p ≤ k) (hk' : p ≤ k') : φ^[k] (v (c + k)) = φ^[k'] (v (c + k')) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  exact settled hφ hb le_rfl (by rw [base_iterate hφ, base_iterate hφ, hv, hv]; push_cast; ring)

end Settled

end MLC.Tiles
