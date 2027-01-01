import MlcUnconditional.PrimitiveWidths

/-!
# The first piece of an arc

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, primitive levels. No code of Kurik, no result of Jaswal.

* `startSides`: the sides of the images of the bush `C_a`; at the time when the image is `C_0` the side is free.
* `IsWalk.first`: the first address of a walk from `C_a` has these sides. For at most `p` images there are two possibilities.
* **`Frame.width_first_le`**: the good arcs at the time `r ≤ p` from the bush `C_a` to other bushes have together at most twice the width of the classes at the bush `C_{a + r}`.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Tiles

variable {p : ℕ} {s : ZMod p → Bool}

/-- The sides of the images of `C_a`, with the side `σ` at the time when the image is `C_0`. -/
def startSides (s : ZMod p → Bool) (σ : Bool) : ℕ → ZMod p → List Bool
  | 0, _ => []
  | T + 1, a => (if a = 0 then σ else s a) :: startSides s σ T (a + 1)

/-- If no image is `C_0`, the free side does not matter. -/
lemma startSides_congr {σ τ : Bool} {T : ℕ} : ∀ {a : ZMod p}, (∀ r < T, a + r ≠ 0) → startSides s σ T a = startSides s τ T a := by
  induction T with
  | zero => exact fun _ => rfl
  | succ T ih =>
    intro a h
    have h0 : a ≠ 0 := by simpa using h 0 (Nat.succ_pos T)
    simp only [startSides, h0, ite_false]
    rw [ih fun r hr => by have := h (r + 1) (Nat.succ_lt_succ hr); push_cast at this; rwa [add_assoc, add_comm 1]]

/-- A walk without pieces stays at its place. -/
lemma IsWalk.eq_of_nil {T : ℕ} : ∀ {a b : ZMod p}, IsWalk (steady s) T a b [] → a = b := by
  induction T with
  | zero => intro a b h; cases h; rfl
  | succ T ih =>
    rintro a b ⟨σ, τ, -, -, h⟩
    have key : ∀ {σ τ : Bool} {i j : ZMod p} {l : List (Address p)}, Runs (IsWalk (steady s) T) σ i τ j l → l = [] → i = j := by
      intro σ τ i j l h
      induction h with
      | run σ h1 =>
        intro h2
        rw [List.map_eq_nil_iff] at h2
        subst h2; exact ih h1
      | cross h1 _ ih' =>
        intro h2
        obtain ⟨h3, h4⟩ := List.append_eq_nil_iff.1 h2
        rw [List.map_eq_nil_iff] at h3
        subst h3; exact (ih h1).trans (ih' h4)
    exact add_right_cancel (key h rfl)

/-- **The first address of a walk.** The walk has at most `p` images. -/
theorem IsWalk.first {T : ℕ} : ∀ {a b : ZMod p} {w : Address p} {l : List (Address p)}, T ≤ p → IsWalk (steady s) T a b (w :: l) → (∃ σ, w.1 = startSides s σ T a) ∧ w.2.1 = a + T := by
  induction T with
  | zero =>
    intro a b w l _ h
    cases h with
    | cons h => exact ⟨⟨true, rfl⟩, by simp⟩
  | succ T ih =>
    rintro a b w l hT ⟨σ, τ, hσ, -, h⟩
    -- the side of the first piece
    have key : ∀ {σ τ : Bool} {i j : ZMod p} {l : List (Address p)}, Runs (IsWalk (steady s) T) σ i τ j l → ∀ {w l'}, l = w :: l' → ∃ σ' w', w = onSide σ' w' ∧ (σ' = σ ∨ i = 1) ∧ ∃ b l'', IsWalk (steady s) T i b (w' :: l'') := by
      intro σ τ i j l h
      induction h with
      | @run σ i j l h1 =>
        intro w l' h2
        obtain ⟨w', l'', h3, h4, h5⟩ := List.map_eq_cons_iff.1 h2
        subst h3
        exact ⟨σ, w', h4.symm, .inl rfl, j, l'', h1⟩
      | @cross σ σ' τ i j l₁ l₂ h1 _ ih' =>
        intro w l' h2
        cases l₁ with
        | nil =>
          obtain rfl := h1.eq_of_nil
          obtain ⟨ρ, w', h3, -, h5⟩ := ih' h2
          exact ⟨ρ, w', h3, .inr rfl, h5⟩
        | cons w₁ l₁ =>
          rw [List.map_cons, List.cons_append] at h2
          obtain ⟨h3, -⟩ := List.cons.inj h2
          exact ⟨σ, w₁, h3.symm, .inl rfl, 1, l₁, h1⟩
    obtain ⟨σ', w', rfl, h1, b', l'', h2⟩ := key h rfl
    obtain ⟨⟨ρ, h3⟩, h4⟩ := ih (by omega) h2
    refine ⟨?_, by show w'.2.1 = _; rw [h4]; push_cast; ring⟩
    show ∃ σ, σ' :: w'.1 = _
    by_cases ha : a = 0
    · -- the later images are not `C_0`
      refine ⟨σ', ?_⟩
      simp only [startSides, ha, ite_true]
      rw [h3, ha]
      congr 1
      refine startSides_congr fun r hr h0 => ?_
      have h5 : ((1 + r : ℕ) : ZMod p) = 0 := by push_cast; simpa using h0
      rw [ZMod.natCast_eq_zero_iff] at h5
      exact absurd (Nat.le_of_dvd (by omega) h5) (by omega)
    · refine ⟨ρ, ?_⟩
      have h6 : σ' = s a := by
        rcases h1 with h1 | h1
        · rw [h1]; exact hσ.resolve_left ha
        · exact absurd (by simpa using h1) ha
      simp only [startSides, ha, ite_false]
      rw [h3, h6]

end MLC.Tiles

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ} {k : ℕ} {Y : Set ℂ} {P : ℂ → ℂ} {K : Fin k → Set ℂ} {Pa : Fin k → ℂ → ℂ} {next : Fin k → Fin k} {α : Type*} {xs ys : α → ℝ} {h h' : α → Fin k} {E : Set ℂ} {U : Bool → Set ℂ} {N : ℕ} {p : ℕ} {e : ZMod p → Fin k} {k' T : ℕ} {I : Fin k' → Set ℂ} {b : Fin k' → Fin k} {P' : ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ} {s : ZMod p → Bool}

/-- **The good arcs that start at one bush.** -/
theorem Frame.width_first_le [Fintype α] (X : Frame ω c Y P K Pa next xs ys h h' E N U e) (hs : TwoSides (fold ω c) (K ∘ e) U s) (hT : T ≤ N + 1) (hTp : T ≤ p) (L : Level ω c Y P K T I b P' Pa') (hloop : ∀ a, h a ≠ h' a) {Y₁ : Set ℂ} (hY : ∀ y ∈ Y₁, y ∉ ⋃ d, I d → (fold ω c)^[T] y ∈ Y) (a : ZMod p) :
    width {R | ∃ (b' : ZMod p) (γ : ℝ → ℂ), a ≠ b' ∧ Bridge Y₁ (K (e a)) (K (e b')) γ ∧ GoodAt ω c Y P Pa xs ys h h' T I b γ ∧ R = γ '' Icc 0 1} ≤ 2 * ∑ a' with h a' = e (a + T) ∨ h' a' = e (a + T), pathWidth Y (K (h a')) (K (h' a')) (arcPath P xs ys a') := by
  classical
  set 𝒮 : Set (Set ℂ) := ⋃ a' ∈ Finset.univ.filter fun a' => h a' = e (a + T) ∨ h' a' = e (a + T), (liftFam ω c Y P K Pa xs ys h h' U e T I b a' (startSides s true T a) ∪ liftFam ω c Y P K Pa xs ys h h' U e T I b a' (startSides s false T a)) with h𝒮
  refine (width_le_of_overflow (𝒮 := 𝒮) ?_).trans ?_
  · rintro _ ⟨b', γ, hab, hγ, hg, rfl⟩ hA
    obtain ⟨l, h1, -, h3⟩ := X.exists_walk hs hT L hY hγ hA hg
    cases l with
    | nil => exact absurd (IsWalk.eq_of_nil h1) hab
    | cons x l =>
      obtain ⟨⟨σ, h4⟩, h5⟩ := IsWalk.first hTp h1
      obtain ⟨h6, h7, h8⟩ := h3 x (by simp)
      obtain ⟨a', h9, h10⟩ := X.exists_liftFam L h6
      refine ⟨x.2, mem_iUnion₂.2 ⟨a', Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩, h7, h8⟩
      · rw [← h5]; exact h10.imp And.left And.left
      · rw [h4] at h9
        cases σ
        exacts [.inr h9, .inl h9]
  · refine (width_biUnion_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a' _ => ?_
    rw [two_mul]
    exact (width_union_le _ _).trans (add_le_add (X.width_lift_le L (hloop a') _) (X.width_lift_le L (hloop a') _))

end

end MLC.Waves
