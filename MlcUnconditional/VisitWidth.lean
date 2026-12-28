import MlcUnconditional.Itineraries
import MlcUnconditional.ManyPieces

/-!
# Arcs between bushes that are not in one flower are narrow

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/plans/literature_gaps.md`, "A shorter way through stage 7", points 5 and 6. No code of Kurik, no result of Jaswal; that many visits make a class narrow is an idea of his notes.

The islands of the time `T` cut an arc into pieces. The *address* of a piece consists of the sides of its images at the times `0, …, T - 1`, and of the labels of the two bushes that `f^T` of the piece joins. Pieces with one address are homotopic up to the second label, so the family of them has the width of one class of arcs at a bush, and **the degree of `f^T` does not enter**. This is the hypothesis `hM` below; the sides are meant up to homotopy, an arc need not stay on one side.

* `IsWalk s T a b l`: the list `l` of addresses is possible for an arc from `C_a` to `C_b`. By recursion over the time: the image of the walk is a walk from `C_{a + 1}` to `C_{b + 1}`, and the side changes only when this walk is at `C_1`.
* `IsWalk.append`; `Runs.sides`: a walk between two sides contains one to the preimage of `C_1` on the first side, and one from there on the second side.
* **`exists_addresses`**: there are `visits s T a b` addresses that occur in this order in every walk from `C_a` to `C_b`.
* **`width_le_visits`**: so a family of arcs with such walks has width at most `M / visits s T a b`.
* **`width_le_of_not_flower`**: at most `M / (h + 1)` at the time `T = h (T₀ + p)` if `b - a` is not in the flower of the time `T₀`.
-/

open Set MeasureTheory
open scoped ENNReal

namespace MLC.Tiles

open MLC.Waves

variable {p : ℕ}

/-- The address of a piece: the sides of its images, and the labels of the ends of the last image. -/
abbrev Address (p : ℕ) := List Bool × ZMod p × ZMod p

/-- The address of a piece on the side `σ` whose image has the address `e`. -/
def onSide (σ : Bool) (e : Address p) : Address p := (σ :: e.1, e.2)

/-- A list of pieces one after the other, at the time `0`. -/
inductive Steps : ZMod p → ZMod p → List (Address p) → Prop
  | nil (a : ZMod p) : Steps a a []
  | cons {a b c : ZMod p} {l : List (Address p)} : Steps b c l → Steps a c (([], a, b) :: l)

/-- A walk with sides. The images of the pieces are walks in the sense of `R`; the side changes only at `C_1`. -/
inductive Runs (R : ZMod p → ZMod p → List (Address p) → Prop) : Bool → ZMod p → Bool → ZMod p → List (Address p) → Prop
  | run (σ : Bool) {i j : ZMod p} {l : List (Address p)} : R i j l → Runs R σ i σ j (l.map (onSide σ))
  | cross {σ σ' τ : Bool} {i j : ZMod p} {l l' : List (Address p)} : R i 1 l → Runs R σ' 1 τ j l' → Runs R σ i τ j (l.map (onSide σ) ++ l')

/-- **The possible lists of addresses** of an arc from `C_a` to `C_b`. The bush `C_a` is on the side `s a`, and `C_0` is on both sides. -/
def IsWalk (s : ℕ → ZMod p → Bool) : ℕ → ZMod p → ZMod p → List (Address p) → Prop
  | 0, a, b, l => Steps a b l
  | T + 1, a, b, l => ∃ σ τ, (a = 0 ∨ σ = s T a) ∧ (b = 0 ∨ τ = s T b) ∧ Runs (IsWalk s T) σ (a + 1) τ (b + 1) l

lemma Steps.append {a b c : ZMod p} {l l' : List (Address p)} (h : Steps a b l) (h' : Steps b c l') : Steps a c (l ++ l') := by
  induction h with
  | nil => exact h'
  | cons _ ih => exact .cons (ih h')

section Runs

variable {R : ZMod p → ZMod p → List (Address p) → Prop} (hR : ∀ {a b c l l'}, R a b l → R b c l' → R a c (l ++ l'))

include hR

lemma Runs.append {σ τ υ : Bool} {i j k : ZMod p} {l l' : List (Address p)} (h : Runs R σ i τ j l) (h' : Runs R τ j υ k l') : Runs R σ i υ k (l ++ l') := by
  induction h with
  | run σ h =>
    cases h' with
    | run _ h' => rw [← List.map_append]; exact .run _ (hR h h')
    | cross h1 h2 => rw [← List.append_assoc, ← List.map_append]; exact .cross (hR h h1) h2
  | cross h1 _ ih => rw [List.append_assoc]; exact .cross h1 (ih h')

omit hR in
lemma Runs.append_cross {σ τ τ' υ : Bool} {i k : ZMod p} {l l' : List (Address p)} (h : Runs R σ i τ 1 l) (h' : Runs R τ' 1 υ k l') : Runs R σ i υ k (l ++ l') := by
  generalize hj : (1 : ZMod p) = j at h
  induction h with
  | run σ h => subst hj; exact .cross h h'
  | cross h1 _ ih => rw [List.append_assoc]; exact .cross h1 (ih hj)

omit hR in
/-- **A walk, side by side**: to the first visit of `C_1` and from the last one, or a walk on one side. -/
lemma Runs.sides {σ τ : Bool} {i j : ZMod p} {l : List (Address p)} (h : Runs R σ i τ j l) :
    (∃ l₁ l₂, (l₁.map (onSide σ) ++ l₂.map (onSide τ)).Sublist l ∧ R i 1 l₁ ∧ R 1 j l₂) ∨ (σ = τ ∧ ∃ l₁, l₁.map (onSide σ) = l ∧ R i j l₁) := by
  induction h with
  | run σ h => exact .inr ⟨rfl, _, rfl, h⟩
  | @cross σ σ' τ i j l l' h1 _ ih =>
    left
    rcases ih with ⟨l₁, l₂, h2, _, h4⟩ | ⟨rfl, l₁, rfl, h2⟩
    · exact ⟨l, l₂, (List.Sublist.refl _).append ((List.sublist_append_right _ _).trans h2), h1, h4⟩
    · exact ⟨l, l₁, .refl _, h1, h2⟩

/-- On one side there is a walk from the first place to the last one. -/
lemma Runs.one_side {σ : Bool} {i j : ZMod p} {l : List (Address p)} (h : Runs R σ i σ j l) : ∃ l₁, (l₁.map (onSide σ)).Sublist l ∧ R i j l₁ := by
  rcases h.sides with ⟨l₁, l₂, h1, h2, h3⟩ | ⟨_, l₁, h1, h2⟩
  · exact ⟨l₁ ++ l₂, by rwa [List.map_append], hR h2 h3⟩
  · exact ⟨l₁, h1 ▸ .refl _, h2⟩

end Runs

variable {s : ℕ → ZMod p → Bool}

lemma IsWalk.nil (T : ℕ) (a : ZMod p) : IsWalk s T a a [] := by
  induction T generalizing a with
  | zero => exact Steps.nil a
  | succ T ih => exact ⟨s T a, s T a, .inr rfl, .inr rfl, .run _ (ih (a + 1))⟩

lemma IsWalk.append {T : ℕ} {a b c : ZMod p} {l l' : List (Address p)} (h : IsWalk s T a b l) (h' : IsWalk s T b c l') : IsWalk s T a c (l ++ l') := by
  induction T generalizing a b c l l' with
  | zero => exact Steps.append h h'
  | succ T ih =>
    obtain ⟨σ, τ, h1, h2, h3⟩ := h
    obtain ⟨σ', τ', h1', h2', h3'⟩ := h'
    refine ⟨σ, τ', h1, h2', ?_⟩
    by_cases hb : b = 0
    · subst hb
      rw [zero_add] at h3 h3'
      exact h3.append_cross h3'
    · have e : τ = σ' := (h2.resolve_left hb).trans (h1'.resolve_left hb).symm
      subst e
      exact h3.append ih h3'

/-- The address `e` has the sides `w.1`, and its last image leaves the bush `C_{w.2}`. -/
def Fits (e : Address p) (w : List Bool × ZMod p) : Prop := e.1 = w.1 ∧ e.2.1 = w.2 ∧ e.2.2 ≠ w.2

lemma Fits.onSide {e : Address p} {w : List Bool × ZMod p} (h : Fits e w) (σ : Bool) : Fits (onSide σ e) (σ :: w.1, w.2) := ⟨by rw [Tiles.onSide, h.1], h.2.1, h.2.2⟩

/-- `W` is a list of addresses that occur in this order in every walk. -/
def Occur (s : ℕ → ZMod p → Bool) (T : ℕ) (a b : ZMod p) (W : List (List Bool × ZMod p)) : Prop := ∀ l, IsWalk s T a b l → ∃ m, m.Sublist l ∧ List.Forall₂ Fits m W

lemma forall₂_onSide {m : List (Address p)} {W : List (List Bool × ZMod p)} (h : List.Forall₂ Fits m W) (σ : Bool) : List.Forall₂ Fits (m.map (onSide σ)) (W.map fun w => (σ :: w.1, w.2)) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun _ _ h => h.onSide σ

/-- **The addresses that no walk avoids**: as many as `visits` counts. -/
theorem exists_addresses (s : ℕ → ZMod p → Bool) (T : ℕ) (a b : ZMod p) (hab : a ≠ b) : ∃ W, W.length = visits s T a b ∧ Occur s T a b W := by
  induction T generalizing a b with
  | zero =>
    refine ⟨[([], a)], by simp [visits, hab], fun l hl => ?_⟩
    -- the first piece that leaves the bush
    change Steps a b l at hl
    induction hl with
    | nil => exact absurd rfl hab
    | @cons a b c l _ ih =>
      by_cases hb : b = a
      · subst hb
        obtain ⟨m, h1, h2⟩ := ih hab
        exact ⟨m, h1.cons _, h2⟩
      · exact ⟨[([], a, b)], by simp, .cons ⟨rfl, rfl, hb⟩ .nil⟩
  | succ T ih =>
    have hone : ∀ x : ZMod p, x ≠ 0 → x + 1 ≠ 1 := fun x hx e => hx (by simpa using e)
    rw [visits]
    split_ifs with h
    · obtain ⟨W, h1, h2⟩ := ih _ _ (hone a h.1)
      obtain ⟨W', h1', h2'⟩ := ih _ _ (hone b h.2.1).symm
      refine ⟨W.map (fun w => (s T a :: w.1, w.2)) ++ W'.map fun w => (s T b :: w.1, w.2), by simp [h1, h1'], ?_⟩
      rintro l ⟨σ, τ, h3, h4, h5⟩
      obtain rfl := h3.resolve_left h.1
      obtain rfl := h4.resolve_left h.2.1
      rcases h5.sides with ⟨l₁, l₂, h6, h7, h8⟩ | ⟨h6, _⟩
      · obtain ⟨m, hm, hmW⟩ := h2 l₁ h7
        obtain ⟨m', hm', hmW'⟩ := h2' l₂ h8
        exact ⟨_, ((hm.map _).append (hm'.map _)).trans h6, List.rel_append (forall₂_onSide hmW _) (forall₂_onSide hmW' _)⟩
      · exact absurd h6 h.2.2
    · obtain ⟨W, h1, h2⟩ := ih (a + 1) (b + 1) (by simpa using hab)
      -- both ends can be put on one side
      set υ := if a = 0 then s T b else s T a with hυ
      refine ⟨W.map fun w => (υ :: w.1, w.2), by simp [h1], ?_⟩
      rintro l ⟨σ, τ, h3, h4, h5⟩
      have hside : ∃ l₁, (l₁.map (onSide υ)).Sublist l ∧ IsWalk s T (a + 1) (b + 1) l₁ := by
        by_cases ha : a = 0
        · subst ha
          obtain rfl := h4.resolve_left (Ne.symm hab)
          rw [hυ, ite_eq_left rfl]
          rw [zero_add] at h5 ⊢
          exact Runs.one_side IsWalk.append (.cross (σ := s T b) (IsWalk.nil T 1) h5)
        obtain rfl := h3.resolve_left ha
        rw [hυ, ite_eq_right ha]
        by_cases hb : b = 0
        · subst hb
          rw [zero_add] at h5 ⊢
          obtain ⟨l₁, h6, h7⟩ := (h5.append_cross (.run (s T a) (IsWalk.nil T 1))).one_side IsWalk.append
          exact ⟨l₁, by simpa using h6, h7⟩
        · obtain rfl := h4.resolve_left hb
          have e : s T a = s T b := by by_contra e; exact h ⟨ha, hb, e⟩
          rw [← e] at h5
          exact h5.one_side IsWalk.append
      obtain ⟨l₁, h6, h7⟩ := hside
      obtain ⟨m, hm, hmW⟩ := h2 l₁ h7
      exact ⟨_, (hm.map _).trans h6, forall₂_onSide hmW _⟩

/-- **Arcs that visit many islands are narrow.** The pieces with the address `e` are in the family `piece e`; those with given sides that leave a given bush have width at most `M`. -/
theorem width_le_visits {M : ℝ≥0∞} {T : ℕ} {a b : ZMod p} (hab : a ≠ b) {piece : Address p → Set (Set ℂ)} (hM : ∀ w, width {P | ∃ e, Fits e w ∧ P ∈ piece e} ≤ M) {𝒯 : Set (Set ℂ)}
    (h : ∀ R ∈ 𝒯, IsArc R → ∃ l : List (Address p × Set ℂ), IsWalk s T a b (l.map Prod.fst) ∧ l.Pairwise (fun x y => Disjoint x.2 y.2) ∧ ∀ x ∈ l, x.2 ∈ piece x.1 ∧ IsArc x.2 ∧ x.2 ⊆ R) : width 𝒯 ≤ M / visits s T a b := by
  obtain ⟨W, h1, h2⟩ := exists_addresses s T a b hab
  have hpos := (treeDist_visits s T).pos a b hab
  rw [← h1] at hpos ⊢
  have : Nonempty (Fin W.length) := ⟨⟨0, hpos⟩⟩
  have h4 := width_le_div (𝒯 := 𝒯) (𝒮 := fun k : Fin W.length => {P | ∃ e, Fits e (W.get k) ∧ P ∈ piece e}) (fun k => hM _) fun R hR hR' => by
    obtain ⟨l, hl, hd, hP⟩ := h R hR hR'
    obtain ⟨m, hm, hmW⟩ := h2 _ hl
    obtain ⟨m, hml, rfl⟩ := List.sublist_map_iff.1 hm
    rw [List.forall₂_map_left_iff] at hmW
    obtain ⟨hlen, hg⟩ := List.forall₂_iff_get.1 hmW
    have hk : ∀ k : Fin W.length, (k : ℕ) < m.length := fun k => by rw [hlen]; exact k.2
    refine ⟨fun k => (m.get ⟨k, hk k⟩).2, fun k => ?_, fun k k' hkk => ?_⟩
    · obtain ⟨h5, h6, h7⟩ := hP _ (hml.subset (List.get_mem m ⟨k, hk k⟩))
      exact ⟨⟨_, hg k (hk k) k.2, h5⟩, h6, h7⟩
    · have h6 := List.pairwise_iff_get.1 (hd.sublist hml)
      rcases lt_or_gt_of_ne hkk with h7 | h7
      · exact h6 ⟨k, hk k⟩ ⟨k', hk k'⟩ h7
      · exact (h6 ⟨k', hk k'⟩ ⟨k, hk k⟩ h7).symm
  simpa using h4

/-- **Arcs between bushes that are not in one flower are narrow.** -/
theorem width_le_of_not_flower [NeZero p] {s : ZMod p → Bool} {M : ℝ≥0∞} {T₀ h : ℕ} {a b : ZMod p} (hab : b - a ∉ (treeDist_visits (steady s) T₀).nextTo) {piece : Address p → Set (Set ℂ)} (hM : ∀ w, width {P | ∃ e, Fits e w ∧ P ∈ piece e} ≤ M) {𝒯 : Set (Set ℂ)}
    (hT : ∀ R ∈ 𝒯, IsArc R → ∃ l : List (Address p × Set ℂ), IsWalk (steady s) (h * (T₀ + p)) a b (l.map Prod.fst) ∧ l.Pairwise (fun x y => Disjoint x.2 y.2) ∧ ∀ x ∈ l, x.2 ∈ piece x.1 ∧ IsArc x.2 ∧ x.2 ⊆ R) : width 𝒯 ≤ M / (h + 1) := by
  have hne : a ≠ b := fun e => hab (by rw [e, sub_self]; exact zero_mem _)
  refine (width_le_visits hne hM hT).trans (ENNReal.div_le_div_left ?_ _)
  exact_mod_cast visits_growth s T₀ h a b hab

end MLC.Tiles
