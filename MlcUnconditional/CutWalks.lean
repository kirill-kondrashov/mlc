import MlcUnconditional.VisitWidth

/-!
# Chains of islands on the two sides of one cut are walks

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

As in `IslandWalks.lean`, but with one cut for all times and without arcs: a step of a chain is a pair of islands `(I, J)`. All that is used of an arc from `I` to `J` is that at every time the images of the two islands are on one side of the cut, where the bush `C_0` is on both sides.

* `HasAddr`: the address of a pair of islands; `Sided`: a pair whose images are on one side at all times; `PTrail`: a chain of such pairs.
* **`TwoSides.isWalk`**: the addresses of a chain from `C_a` to `C_b` form a walk.
* **`TwoSides.exists_pieces`**: the same with a list of arcs beside the pairs; this is the form in which `width_le_of_not_flower` and `exists_essential` use it.
-/

open Set

namespace MLC.Tiles

variable {p : ℕ} {f : ℂ → ℂ} {C : ZMod p → Set ℂ} {U : Bool → Set ℂ} {s : ZMod p → Bool}

/-- The bushes `C_a` and the two sides `U` of the cut. -/
structure TwoSides (f : ℂ → ℂ) (C : ZMod p → Set ℂ) (U : Bool → Set ℂ) (s : ZMod p → Bool) : Prop where
  disj : Disjoint (U true) (U false)
  image : ∀ a, f '' C a ⊆ C (a + 1)
  bushes : ∀ a b, a ≠ b → Disjoint (C a) (C b)
  side : ∀ a, a ≠ 0 → C a ⊆ U (s a)

/-- Both islands are on the side `σ`, or over the bush `C_1`. -/
def OnSide (f : ℂ → ℂ) (C : ZMod p → Set ℂ) (U : Bool → Set ℂ) (σ : Bool) (x : Set ℂ × Set ℂ) : Prop := (f '' x.1 ⊆ C 1 ∨ x.1 ⊆ U σ) ∧ (f '' x.2 ⊆ C 1 ∨ x.2 ⊆ U σ)

/-- The images of the two islands. -/
def images (f : ℂ → ℂ) (x : Set ℂ × Set ℂ) : Set ℂ × Set ℂ := (f '' x.1, f '' x.2)

/-- The address of a pair of islands of the time `T`. -/
def HasAddr (f : ℂ → ℂ) (C : ZMod p → Set ℂ) (U : Bool → Set ℂ) : ℕ → Set ℂ × Set ℂ → Address p → Prop
  | 0, x, w => w.1 = [] ∧ x.1 ⊆ C w.2.1 ∧ x.2 ⊆ C w.2.2
  | T + 1, x, w => ∃ σ w', w = onSide σ w' ∧ OnSide f C U σ x ∧ HasAddr f C U T (images f x) w'

/-- A pair of islands of the time `T` whose images are on one side at all times. -/
def Sided (f : ℂ → ℂ) (C : ZMod p → Set ℂ) (U : Bool → Set ℂ) : ℕ → Set ℂ × Set ℂ → Prop
  | 0, x => (∃ a, x.1 ⊆ C a) ∧ ∃ a, x.2 ⊆ C a
  | T + 1, x => (∃ σ, OnSide f C U σ x) ∧ Sided f C U T (images f x)

/-- Pairs of islands one after the other. -/
inductive PTrail (f : ℂ → ℂ) (C : ZMod p → Set ℂ) (U : Bool → Set ℂ) (T : ℕ) : Set ℂ → Set ℂ → List (Set ℂ × Set ℂ) → Prop
  | nil (I : Set ℂ) : PTrail f C U T I I []
  | cons {I J K : Set ℂ} {l : List (Set ℂ × Set ℂ)} : Sided f C U T (I, J) → J.Nonempty → PTrail f C U T J K l → PTrail f C U T I K ((I, J) :: l)

lemma PTrail.append {T : ℕ} {I J K : Set ℂ} {l l' : List (Set ℂ × Set ℂ)} (h : PTrail f C U T I J l) (h' : PTrail f C U T J K l') : PTrail f C U T I K (l ++ l') := by
  induction h with
  | nil => exact h'
  | cons h1 h2 _ ih => exact .cons h1 h2 (ih h')

namespace TwoSides

variable (H : TwoSides f C U s)
include H

lemma side_unique {A : Set ℂ} (hne : A.Nonempty) {σ τ : Bool} (h : A ⊆ U σ) (h' : A ⊆ U τ) : σ = τ := by
  obtain ⟨z, hz⟩ := hne
  cases σ <;> cases τ
  · rfl
  · exact absurd (h hz) (disjoint_left.1 H.disj (h' hz))
  · exact absurd (h' hz) (disjoint_left.1 H.disj (h hz))
  · rfl

lemma bush_unique {A : Set ℂ} (hne : A.Nonempty) {a b : ZMod p} (h : A ⊆ C a) (h' : A ⊆ C b) : a = b := by
  by_contra hab
  obtain ⟨z, hz⟩ := hne
  exact disjoint_left.1 (H.bushes a b hab) (h hz) (h' hz)

/-- **The step**: a part of the chain that has already been followed on the side `σ`, and the rest. -/
lemma runs {T : ℕ} (ih : ∀ a b I K l, I.Nonempty → I ⊆ C a → K ⊆ C b → PTrail f C U T I K l → ∃ W, List.Forall₂ (HasAddr f C U T) l W ∧ IsWalk (steady s) T a b W) {I K : Set ℂ} {l : List (Set ℂ × Set ℂ)} (h : PTrail f C U (T + 1) I K l) {b : ZMod p} (hK : K ⊆ C b) (hI : I.Nonempty) :
    ∀ (i : ZMod p) (σ : Bool) (m : List (Set ℂ × Set ℂ)) (I₀ : Set ℂ), I₀.Nonempty → I₀ ⊆ C i → (f '' I ⊆ C 1 ∨ I ⊆ U σ) → PTrail f C U T I₀ (f '' I) (m.map (images f)) → (∀ x ∈ m, OnSide f C U σ x) →
      ∃ τ W, (b = 0 ∨ τ = s b) ∧ List.Forall₂ (HasAddr f C U (T + 1)) (m ++ l) W ∧ Runs (IsWalk (steady s) T) σ i τ (b + 1) W := by
  -- the addresses of the first part
  have key : ∀ (j k : ZMod p) (σ : Bool) (m : List (Set ℂ × Set ℂ)) (I₀ K₀ : Set ℂ), I₀.Nonempty → I₀ ⊆ C j → K₀ ⊆ C k → PTrail f C U T I₀ K₀ (m.map (images f)) → (∀ x ∈ m, OnSide f C U σ x) → ∃ W, List.Forall₂ (HasAddr f C U (T + 1)) m (W.map (onSide σ)) ∧ IsWalk (steady s) T j k W := by
    intro j k σ m I₀ K₀ h0 h0' h0'' h1 h2
    obtain ⟨W, h3, h4⟩ := ih _ _ _ _ _ h0 h0' h0'' h1
    refine ⟨W, ?_, h4⟩
    rw [List.forall₂_map_left_iff] at h3
    rw [List.forall₂_map_right_iff]
    clear h1 h4
    induction h3 with
    | nil => exact .nil
    | cons h5 _ ih' => exact .cons ⟨σ, _, rfl, h2 _ (by simp), h5⟩ (ih' fun e he => h2 e (by simp [he]))
  induction h with
  | nil I =>
    intro i σ m I₀ g0 g1 h1 h2 h3
    obtain ⟨W, h4, h5⟩ := key i (b + 1) σ m I₀ _ g0 g1 ((image_mono hK).trans (H.image b)) h2 h3
    refine ⟨σ, W.map (onSide σ), ?_, by simpa using h4, .run σ h5⟩
    by_cases hb : b = 0
    · exact .inl hb
    · right
      rcases h1 with h1 | h1
      · have := H.bush_unique (hI.image f) h1 ((image_mono hK).trans (H.image b))
        exact absurd (by simpa using this.symm) hb
      · exact H.side_unique hI h1 (hK.trans (H.side b hb))
  | @cons I J K l h1 hJ _ ih' =>
    intro i σ m I₀ g0 g1 h4 h5 h6
    obtain ⟨⟨σ', hσ'⟩, h2⟩ := h1
    have hstep : PTrail f C U T (f '' I) (f '' J) ([(I, J)].map (images f)) := .cons h2 (hJ.image f) (.nil _)
    by_cases hI1 : f '' I ⊆ C 1
    · -- the walk is at `C_1`
      obtain ⟨W, h7, h8⟩ := key i 1 σ m I₀ _ g0 g1 hI1 h5 h6
      obtain ⟨τ, W', h9, h10, h11⟩ := ih' hK hJ 1 σ' [(I, J)] _ (hI.image f) hI1 hσ'.2 hstep (by simpa using hσ')
      exact ⟨τ, _, h9, List.rel_append h7 (by simpa using h10), .cross h8 h11⟩
    · have hIσ := h4.resolve_left hI1
      obtain rfl := H.side_unique hI hIσ (hσ'.1.resolve_left hI1)
      obtain ⟨τ, W', h9, h10, h11⟩ := ih' hK hJ i σ (m ++ [(I, J)]) I₀ g0 g1 hσ'.2 (by rw [List.map_append]; exact h5.append hstep) (by
        intro e' he'
        rcases List.mem_append.1 he' with h | h
        · exact h6 e' h
        · rw [List.mem_singleton.1 h]; exact hσ')
      exact ⟨τ, W', h9, by simpa using h10, h11⟩

/-- **The addresses of a chain form a walk.** -/
theorem isWalk (T : ℕ) : ∀ (a b : ZMod p) (I K : Set ℂ) (l : List (Set ℂ × Set ℂ)), I.Nonempty → I ⊆ C a → K ⊆ C b → PTrail f C U T I K l → ∃ W, List.Forall₂ (HasAddr f C U T) l W ∧ IsWalk (steady s) T a b W := by
  induction T with
  | zero =>
    intro a b I K l hI hIa hK h
    induction h generalizing a with
    | nil I =>
      obtain rfl := H.bush_unique hI hIa hK
      exact ⟨[], .nil, Steps.nil a⟩
    | cons h1 hJ _ ih =>
      obtain ⟨-, j, hj⟩ := h1
      obtain ⟨W, h4, h5⟩ := ih j hJ hj hK
      exact ⟨([], a, j) :: W, .cons ⟨rfl, hIa, hj⟩ h4, Steps.cons h5⟩
  | succ T ih =>
    intro a b I K l hI hIa hK h
    have h0 : f '' I ⊆ C (a + 1) := (image_mono hIa).trans (H.image a)
    obtain ⟨τ, W, h1, h2, h3⟩ := H.runs ih h hK hI (a + 1) (s a) [] _ (hI.image f) h0 (by
      by_cases ha : a = 0
      · left; rwa [ha, zero_add] at h0
      · exact .inr (hIa.trans (H.side a ha))) (.nil _) (by simp)
    exact ⟨W, by simpa using h2, s a, τ, .inr rfl, h1, h3⟩

/-- **A chain with arcs beside its steps.** -/
theorem exists_pieces {T : ℕ} {a b : ZMod p} {I K : Set ℂ} (hI : I.Nonempty) (hIa : I ⊆ C a) (hK : K ⊆ C b) {X : Type*} {piece : Address p → Set X} {l : List ((Set ℂ × Set ℂ) × X)} (h : PTrail f C U T I K (l.map Prod.fst)) (hl : ∀ x ∈ l, ∀ w, HasAddr f C U T x.1 w → x.2 ∈ piece w) :
    ∃ l' : List (Address p × X), IsWalk (steady s) T a b (l'.map Prod.fst) ∧ l'.map Prod.snd = l.map Prod.snd ∧ ∀ x ∈ l', x.2 ∈ piece x.1 := by
  obtain ⟨W, h4, h5⟩ := H.isWalk T a b I K _ hI hIa hK h
  suffices h6 : ∃ l' : List (Address p × X), l'.map Prod.fst = W ∧ l'.map Prod.snd = l.map Prod.snd ∧ ∀ x ∈ l', x.2 ∈ piece x.1 by
    obtain ⟨l', rfl, h7, h8⟩ := h6
    exact ⟨l', h5, h7, h8⟩
  rw [List.forall₂_map_left_iff] at h4
  clear h h5
  induction h4 with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | @cons x w l W h5 _ ih =>
    obtain ⟨l', rfl, h7, h8⟩ := ih fun x hx => hl x (by simp [hx])
    exact ⟨(w, x.2) :: l', rfl, by simp [h7], fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hl x (by simp) w h5) (h8 y)⟩

end TwoSides

end MLC.Tiles
