import MlcUnconditional.VisitWidth

/-!
# Arcs between bushes that touch one tile

For stage 7 of `docs/plans/bounded_satellites.md`; Lemma "essential pieces" of `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

The sides `w : List Bool` of an address are the name of a tile of the time `T`; the piece with the address `(w, i, j)` goes through this tile from the island of the label `i` to that of the label `j`. Let `C_a`, `C_b` be bushes with `visits s T a b = 1`: they touch a common tile.

* `tileOf s T a b`: this tile; `tileOf_comm`, `tileOf_congr`: it is the same for all pairs of bushes that pairwise touch a common tile.
* **`exists_essential`**: every walk from `C_a` to `C_b` contains a piece that goes through this tile from `C_a` to `C_b`, or two pieces, one after the other, in this tile, the first of which starts at `C_a` and ends where the second one starts, at an island that is not that of `C_b`.
-/

namespace MLC.Tiles

variable {p : ℕ} {s : ℕ → ZMod p → Bool}

/-- The tile between two bushes that touch one tile. -/
def tileOf (s : ℕ → ZMod p → Bool) : ℕ → ZMod p → ZMod p → List Bool
  | 0, _, _ => []
  | T + 1, a, b => (if a = 0 then s T b else s T a) :: tileOf s T (a + 1) (b + 1)

/-- Two bushes that touch one tile are not separated, and the images touch one tile. -/
lemma visits_one_succ {T : ℕ} {a b : ZMod p} (h : visits s (T + 1) a b = 1) : (a ≠ 0 → b ≠ 0 → s T a = s T b) ∧ visits s T (a + 1) (b + 1) = 1 := by
  have hD := treeDist_visits s T
  rw [visits] at h
  split_ifs at h with hs
  · -- the distances to `C_1` are positive
    exfalso
    have h1 := hD.pos (a + 1) 1 fun e => hs.1 (by simpa using e)
    have h2 := hD.pos 1 (b + 1) fun e => hs.2.1 (by simpa using e.symm)
    omega
  · refine ⟨fun ha hb => ?_, h⟩
    by_contra hne; exact hs ⟨ha, hb, hne⟩

lemma tileOf_comm {T : ℕ} {a b : ZMod p} (hab : a ≠ b) (h : visits s T a b = 1) : tileOf s T a b = tileOf s T b a := by
  induction T generalizing a b with
  | zero => rfl
  | succ T ih =>
    obtain ⟨h1, h2⟩ := visits_one_succ h
    rw [tileOf, tileOf, ih (fun e => hab (add_right_cancel e)) h2]
    congr 1
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun e => hab (ha.trans e.symm)
      simp [ha, hb]
    · by_cases hb : b = 0
      · simp [ha, hb]
      · simp only [ha, hb, ite_false]; exact h1 ha hb

/-- **The tile is the same for all pairs** of bushes that pairwise touch one tile. -/
lemma tileOf_congr {T : ℕ} {a b b' : ZMod p} (hab : a ≠ b) (hab' : a ≠ b') (hb : visits s T a b = 1) (hb' : visits s T a b' = 1) (h : b = b' ∨ visits s T b b' = 1) : tileOf s T a b = tileOf s T a b' := by
  induction T generalizing a b b' with
  | zero => rfl
  | succ T ih =>
    obtain ⟨-, h2⟩ := visits_one_succ hb
    obtain ⟨-, h2'⟩ := visits_one_succ hb'
    have h3 : b + 1 = b' + 1 ∨ visits s T (b + 1) (b' + 1) = 1 := h.imp (fun e => by rw [e]) fun e => (visits_one_succ e).2
    rw [tileOf, tileOf, ih (fun e => hab (add_right_cancel e)) (fun e => hab' (add_right_cancel e)) h2 h2' h3]
    congr 1
    by_cases ha : a = 0
    · subst ha
      simp only [ite_true]
      rcases h with e | e
      · rw [e]
      · exact (visits_one_succ e).1 (Ne.symm hab) (Ne.symm hab')
    · simp [ha]

/-- The first piece that leaves a bush after the last visit, at the time `0`. -/
lemma Steps.exists_leaving {a b : ZMod p} {l : List (Address p)} (h : Steps a b l) (hab : a ≠ b) : ∃ j l', j ≠ a ∧ ((([], a, j) : Address p) :: l').Sublist l ∧ Steps j b l' := by
  induction h with
  | nil => exact absurd rfl hab
  | @cons a i c l h ih =>
    by_cases hi : i = a
    · subst hi
      obtain ⟨j, l', h1, h2, h3⟩ := ih hab
      exact ⟨j, l', h1, h2.cons _, h3⟩
    · exact ⟨i, l, hi, .refl _, h⟩

/-- **All essential pieces are in one tile.** `T`, as a label, is added since the labels of an address are those of the last image. -/
theorem exists_essential {T : ℕ} {a b : ZMod p} (hab : a ≠ b) (h : visits s T a b = 1) {l : List (Address p)} (hl : IsWalk s T a b l) :
    (tileOf s T a b, a + T, b + T) ∈ l ∨ ∃ j j' : ZMod p, j ≠ a + T ∧ j ≠ b + T ∧ j' ≠ j ∧ [(tileOf s T a b, a + T, j), (tileOf s T a b, j, j')].Sublist l := by
  induction T generalizing a b l with
  | zero =>
    simp only [Nat.cast_zero, add_zero, tileOf]
    obtain ⟨j, l', h1, h2, h3⟩ := Steps.exists_leaving hl hab
    by_cases hj : j = b
    · subst hj; exact .inl (h2.subset (by simp))
    · obtain ⟨j', l'', h4, h5, -⟩ := Steps.exists_leaving h3 hj
      refine .inr ⟨j, j', h1, hj, h4, ?_⟩
      have h6 : [(([], j, j') : Address p)].Sublist l' := (List.singleton_sublist.2 (by simp)).trans h5
      exact (h6.cons_cons _).trans h2
  | succ T ih =>
    obtain ⟨h1, h2⟩ := visits_one_succ h
    have hab' : a + 1 ≠ b + 1 := fun e => hab (add_right_cancel e)
    obtain ⟨σ, τ, hσ, hτ, hr⟩ := hl
    -- a walk of the images on the side of the tile
    set ρ := if a = 0 then s T b else s T a with hρ
    obtain ⟨l₁, hl₁, hw⟩ : ∃ l₁, (l₁.map (onSide ρ)).Sublist l ∧ IsWalk s T (a + 1) (b + 1) l₁ := by
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun e => hab (ha.trans e.symm)
        have e1 : ρ = τ := by rw [hρ]; simp only [ha, ite_true]; exact (hτ.resolve_left hb).symm
        rw [e1]
        rcases hr.sides with ⟨l₁, l₂, g1, -, g3⟩ | ⟨e, l₁, g1, g2⟩
        · refine ⟨l₂, (List.sublist_append_right _ _).trans g1, ?_⟩
          rw [ha, zero_add]; exact g3
        · exact ⟨l₁, by rw [← e, g1], g2⟩
      · have e1 : ρ = σ := by rw [hρ]; simp only [ha, ite_false]; exact (hσ.resolve_left ha).symm
        rw [e1]
        by_cases hb : b = 0
        · rcases hr.sides with ⟨l₁, l₂, g1, g2, -⟩ | ⟨e, l₁, g1, g2⟩
          · refine ⟨l₁, (List.sublist_append_left _ _).trans g1, ?_⟩
            rw [hb, zero_add]; exact g2
          · exact ⟨l₁, by rw [g1], g2⟩
        · have e2 : σ = τ := (hσ.resolve_left ha).trans ((h1 ha hb).trans (hτ.resolve_left hb).symm)
          subst e2
          exact Runs.one_side (R := IsWalk s T) (fun h h' => IsWalk.append h h') hr
    have ea : a + ((T + 1 : ℕ) : ZMod p) = a + 1 + T := by push_cast; ring
    have eb : b + ((T + 1 : ℕ) : ZMod p) = b + 1 + T := by push_cast; ring
    rw [ea, eb]
    have et : tileOf s (T + 1) a b = ρ :: tileOf s T (a + 1) (b + 1) := rfl
    rw [et]
    rcases ih hab' h2 hw with h3 | ⟨j, j', h3, h4, h5, h6⟩
    · exact .inl (hl₁.subset (List.mem_map.2 ⟨_, h3, rfl⟩))
    · exact .inr ⟨j, j', h3, h4, h5, by have := (h6.map (onSide ρ)).trans hl₁; simpa [onSide] using this⟩

end MLC.Tiles
