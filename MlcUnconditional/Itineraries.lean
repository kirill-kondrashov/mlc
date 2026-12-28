import Mathlib

/-!
# Many bushes separate two bushes, unless they are in one flower: the combinatorics

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/plans/literature_gaps.md`, "A shorter way through stage 7", point 6. No code of Kurik, no result of Jaswal.

`p` bushes `C_a`, `a : ZMod p`, are permuted by `C_a ↦ C_{a + 1}`. The complement of the bushes and of one vertical arc at each of them is a disc. Its preimages under an iterate (*tiles*) and the preimages of the bushes (*islands*) are the vertices of a tree: a tile is joined with the islands that it touches.

* `not_reachable_avoiding`: two different neighbours of a vertex of an acyclic graph are not joined off this vertex.
* **`nextTo`**: the differences `δ` such that `C_a` and `C_{a + δ}` touch a common tile for all `a` form a subgroup of `ZMod p`.
* `Separation`: the properties of the numbers `X T a b` (one more than the number of islands of the time `T` that every arc of the system from `C_a` to `C_b` has to visit).
* **`Separation.linear_growth`**: if `b - a` is not in the subgroup, then `X (h (T₀ + p)) a b ≥ h + 1`.
-/

namespace MLC.Tiles

open SimpleGraph

/-! ### The tree -/

section Tree

variable {V : Type*} {H : SimpleGraph V}

/-- `u` and `w` are joined by a walk that avoids `x`. -/
def Off (H : SimpleGraph V) (x u w : V) : Prop := ∃ q : H.Walk u w, x ∉ q.support

lemma Off.trans {x u v w : V} (h : Off H x u v) (h' : Off H x v w) : Off H x u w := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := h'
  exact ⟨q.append q', fun hx => (Walk.mem_support_append_iff _ _).1 hx |>.elim hq hq'⟩

lemma Off.of_adj {x u w : V} (h : H.Adj u w) (hu : x ≠ u) (hw : x ≠ w) : Off H x u w := ⟨h.toWalk, by simp [hu, hw]⟩

/-- **Two neighbours of a vertex are not joined off it.** -/
theorem not_reachable_avoiding (hH : H.IsAcyclic) {x u w : V} (hu : H.Adj x u) (hw : H.Adj x w) (h : Off H x u w) : u = w := by
  classical
  by_contra hne
  obtain ⟨q, hq⟩ := h
  have h1 : x ∉ q.toPath.1.support := fun hx => hq (q.support_toPath_subset_support hx)
  set r : H.Walk u w := Walk.cons hu.symm (Walk.cons hw Walk.nil) with hr
  have hrp : r.IsPath := by
    rw [hr, Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨Walk.IsPath.nil, by simpa using hw.ne⟩, ?_⟩
    simp [hu.ne.symm, hne]
  have h2 : q.toPath = ⟨r, hrp⟩ := (hH.subsingleton_path u w).elim _ _
  rw [h2] at h1
  exact h1 (by simp [hr])

variable {p : ℕ} [NeZero p] (c : ZMod p → V) (tile : Set V)

/-- `C_a` and `C_b` touch a common tile. -/
def Share (H : SimpleGraph V) (c : ZMod p → V) (tile : Set V) (a b : ZMod p) : Prop := ∃ ω ∈ tile, H.Adj (c a) ω ∧ H.Adj ω (c b)

variable {c tile}

omit [NeZero p] in
lemma Share.symm {a b : ZMod p} (h : Share H c tile a b) : Share H c tile b a := by
  obtain ⟨ω, h1, h2, h3⟩ := h; exact ⟨ω, h1, h3.symm, h2.symm⟩

omit [NeZero p] in
/-- Two bushes with a common tile are joined off every third one. -/
lemma Share.off (hc : Function.Injective c) (ht : ∀ a, c a ∉ tile) {a b x : ZMod p} (h : Share H c tile a b) (ha : x ≠ a) (hb : x ≠ b) : Off H (c x) (c a) (c b) := by
  obtain ⟨ω, h1, h2, h3⟩ := h
  have hω : c x ≠ ω := fun e => ht x (e ▸ h1)
  exact (Off.of_adj h2 (fun e => ha (hc e)) hω).trans (Off.of_adj h3 hω fun e => hb (hc e))

omit [NeZero p] in
/-- **The third side of a triangle**: if `C_b` shares tiles with `C_a` and `C_d`, and these two are joined off `C_b`, then all three share one tile. -/
lemma Share.triangle (hH : H.IsAcyclic) (ht : ∀ a, c a ∉ tile) {a b d : ZMod p} (h : Share H c tile a b) (h' : Share H c tile b d) (hab : c b ≠ c a) (hbd : c b ≠ c d) (ho : Off H (c b) (c a) (c d)) : Share H c tile a d := by
  obtain ⟨ω, h1, h2, h3⟩ := h
  obtain ⟨ω', h1', h2', h3'⟩ := h'
  have hω : c b ≠ ω := fun e => ht b (e ▸ h1)
  have hω' : c b ≠ ω' := fun e => ht b (e ▸ h1')
  have e := not_reachable_avoiding hH h3.symm h2' (((Off.of_adj h2.symm hω hab).trans ho).trans (Off.of_adj h3'.symm hbd hω'))
  exact ⟨ω, h1, h2, e ▸ h3'⟩

/-- **The differences of bushes that always touch a common tile form a subgroup.** -/
def nextTo (hH : H.IsAcyclic) (hc : Function.Injective c) (ht : ∀ a, c a ∉ tile) : AddSubgroup (ZMod p) where
  carrier := {δ | δ = 0 ∨ ∀ a, Share H c tile a (a + δ)}
  zero_mem' := .inl rfl
  neg_mem' := by
    rintro δ (rfl | h)
    · left; simp
    · right; intro a; have := (h (a + -δ)).symm; rwa [neg_add_cancel_right] at this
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
    have n1 : c (a + δ) ≠ c a := fun e => hδ (by simpa using hc e)
    have n2 : c (a + δ) ≠ c (a + (δ + ε)) := fun e => hε (by simpa using hc e)
    refine h1.triangle hH ht h2 n1 n2 ?_
    by_cases hδε : δ = ε
    · -- go round the orbit of `δ`
      subst hδε
      have key : ∀ k : ℕ, 2 ≤ k → k ≤ addOrderOf δ → Off H (c (a + δ)) (c (a + (δ + δ))) (c (a + k • δ)) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => intro _; rw [two_nsmul]; exact ⟨Walk.nil, by simpa using n2⟩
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
          exact (ih (by omega)).trans (h3.off hc ht (hne k hk (by omega)) (hne (k + 1) (by omega) hk'))
      have hpos : 0 < addOrderOf δ := addOrderOf_pos δ
      have h2' : 2 ≤ addOrderOf δ := by
        by_contra hlt
        have : addOrderOf δ = 1 := by omega
        exact hδ (AddMonoid.addOrderOf_eq_one_iff.1 this)
      have h3 := key _ h2' le_rfl
      rw [addOrderOf_nsmul_eq_zero, add_zero] at h3
      obtain ⟨q, hq⟩ := h3
      exact ⟨q.reverse, by simpa using hq⟩
    · -- the parallelogram
      have h3 := h' a
      have h4 := h (a + ε)
      rw [add_assoc, add_comm ε δ] at h4
      have m1 : a + δ ≠ a := fun e => hδ (by simpa using e)
      have m2 : a + δ ≠ a + ε := fun e => hδε (by simpa using e)
      have m3 : a + δ ≠ a + (δ + ε) := fun e => hε (by simpa using e)
      exact (h3.off hc ht m1 m2).trans (h4.off hc ht m2 m3)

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

end MLC.Tiles
