import MlcUnconditional.VisitWidth
import Mlc.Foundations.FDynExteriorLanding

/-!
# Chains of arcs between the preimages of the bushes are walks

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/plans/literature_gaps.md`, "A shorter way through stage 7", point 6. No code of Kurik, no result of Jaswal.

`E` is a closed connected unbounded set through `c`: the bush `C_1`, one vertical arc at it, and the outside.

* **`exists_halves`**: the points that `f_c` maps off `E` form two disjoint open sets, on each of which `f_c` is injective. They are given by the square root of `w - c` off `E` (`exists_sqrt_sub`).
* `Sides`: the bushes `C_a`, the set `E`, and the two sides.
The arc at `C_1` may depend on the time that is left, since the arcs are straight in different domains; the function `s` may not: the growth of `visits` needs that it is always the same.

* `Trail`: arcs one after the other between islands of the time `T`; `HasAddress`: the address of an arc.
* **`Sides.isWalk`**: the addresses of a trail from `C_a` to `C_b` form a walk (`IsWalk`). So every trail contains the `visits s T a b` addresses of `exists_addresses`. `Sides.width_le`: a family of arcs that follow such trails is narrow. No tree in the plane is needed: the only topology is that a connected set off the preimage of `E` is on one side.
-/

open Set Topology

namespace MLC.Tiles

open MLC.Quadratic

/-! ### The two sides -/

/-- **The two halves of the preimage of the complement of `E`.** -/
theorem exists_halves {c : ℂ} {E : Set ℂ} (hE : IsClosed E) (hEc : IsPreconnected E) (hEb : ¬ Bornology.IsBounded E) (hc : c ∈ E) :
    ∃ U : Bool → Set ℂ, (∀ σ, IsOpen (U σ)) ∧ Disjoint (U true) (U false) ∧ (∀ z, fc c z ∉ E ↔ ∃ σ, z ∈ U σ) ∧ ∀ σ, InjOn (fc c) (U σ) := by
  classical
  have hO : IsOpen Eᶜ := hE.isOpen_compl
  -- a square root on every component
  have h1 : ∀ w : ℂ, ∃ q : ℂ → ℂ, w ∈ Eᶜ → DifferentiableOn ℂ q (connectedComponentIn Eᶜ w) ∧ ∀ z ∈ connectedComponentIn Eᶜ w, q z ^ 2 = z - c := fun w => by
    by_cases hw : w ∈ Eᶜ
    · obtain ⟨q, hq⟩ := exists_sqrt_sub hEc hEb hc hO.connectedComponentIn (isConnected_connectedComponentIn_iff.2 hw) fun z hz => connectedComponentIn_subset _ _ hz
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hw⟩
  have h2 : ∃ q : ℂ → ℂ, ContinuousOn q Eᶜ ∧ ∀ z ∈ Eᶜ, q z ^ 2 = z - c := by
    choose q hq using h1
    set r : Set ℂ → ℂ → ℂ := fun K => if h : ∃ w ∈ Eᶜ, connectedComponentIn Eᶜ w = K then q h.choose else 0 with hr
    have h3 : ∀ w ∈ Eᶜ, ContinuousOn (r (connectedComponentIn Eᶜ w)) (connectedComponentIn Eᶜ w) ∧ ∀ z ∈ connectedComponentIn Eᶜ w, r (connectedComponentIn Eᶜ w) z ^ 2 = z - c := fun w hw => by
      have h : ∃ w' ∈ Eᶜ, connectedComponentIn Eᶜ w' = connectedComponentIn Eᶜ w := ⟨w, hw, rfl⟩
      have e : r (connectedComponentIn Eᶜ w) = q h.choose := by simp only [hr]; rw [dite_eq_left h]
      have h4 := hq _ h.choose_spec.1
      rw [h.choose_spec.2] at h4
      rw [e]; exact ⟨h4.1.continuousOn, h4.2⟩
    refine ⟨fun z => r (connectedComponentIn Eᶜ z) z, fun z hz => ?_, fun z hz => (h3 z hz).2 z (mem_connectedComponentIn hz)⟩
    have h5 : connectedComponentIn Eᶜ z ∈ 𝓝 z := hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz)
    refine (((h3 z hz).1.continuousAt h5).congr ?_).continuousWithinAt
    filter_upwards [h5] with y hy
    rw [connectedComponentIn_eq hy]
  obtain ⟨q, hqc, hq⟩ := h2
  have hf : Continuous (fc c) := by
    have : fc c = fun z => z ^ 2 + c := funext fun z => fc_eq c z
    rw [this]; fun_prop
  have hV : IsOpen (fc c ⁻¹' Eᶜ) := hO.preimage hf
  have hqf : ContinuousOn (fun z => q (fc c z)) (fc c ⁻¹' Eᶜ) := hqc.comp hf.continuousOn fun z hz => hz
  have hsq : ∀ z, fc c z ∈ Eᶜ → q (fc c z) = z ∨ q (fc c z) = -z := fun z hz => by
    have := hq _ hz
    rw [fc_eq, add_sub_cancel_right, ← fc_eq] at this
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this
  have h0 : ∀ z, fc c z ∈ Eᶜ → z ≠ 0 := fun z hz e => by
    subst e; exact hz (by simpa [fc_eq] using hc)
  -- closed in the preimage, and disjoint: so each one is open
  have hopen : ∀ g : ℂ → ℂ, Continuous g → (∀ z, fc c z ∈ Eᶜ → g z ≠ - g z) → (∀ z, fc c z ∈ Eᶜ → q (fc c z) = g z ∨ q (fc c z) = - g z) → IsOpen {z | fc c z ∈ Eᶜ ∧ q (fc c z) = g z} := fun g hg hne hor => by
    have e : {z | fc c z ∈ Eᶜ ∧ q (fc c z) = g z} = fc c ⁻¹' Eᶜ ∩ (fun z => q (fc c z) + g z) ⁻¹' {0}ᶜ := by
      ext z
      refine ⟨fun ⟨h, h'⟩ => ⟨h, fun h'' => hne z h ?_⟩, fun ⟨h, h'⟩ => ⟨h, (hor z h).resolve_right fun h'' => h' ?_⟩⟩
      · have h3 : q (fc c z) + g z = 0 := h''
        rw [h'] at h3; exact eq_neg_of_add_eq_zero_left h3
      · change q (fc c z) + g z = 0
        rw [h'']; ring
    rw [e]
    exact (hqf.add hg.continuousOn).isOpen_inter_preimage hV isOpen_compl_singleton
  have hne : ∀ z : ℂ, z ≠ 0 → z ≠ -z := fun z hz e => hz (self_eq_neg.1 e)
  refine ⟨fun σ => {z | fc c z ∈ Eᶜ ∧ q (fc c z) = bif σ then z else -z}, fun σ => ?_, ?_, fun z => ⟨fun hz => ?_, ?_⟩, fun σ => ?_⟩
  · cases σ
    · exact hopen (fun z => -z) continuous_neg (fun z hz => by simpa using (hne z (h0 z hz)).symm) fun z hz => by simpa using (hsq z hz).symm
    · exact hopen id continuous_id (fun z hz => hne z (h0 z hz)) hsq
  · rw [disjoint_left]
    rintro z ⟨h, h'⟩ ⟨_, h''⟩
    exact hne z (h0 z h) (h'.symm.trans h'')
  · rcases hsq z hz with h | h
    · exact ⟨true, hz, h⟩
    · exact ⟨false, hz, h⟩
  · rintro ⟨σ, h, _⟩; exact h
  · rintro z ⟨_, h⟩ w ⟨_, h'⟩ e
    rw [e, h'] at h
    cases σ
    · simpa using h.symm
    · simpa using h.symm

/-! ### Trails -/

variable {p : ℕ}

/-- The bushes `C_a`, the set `E` through `C_1`, and the two sides of its preimage. -/
structure Sides (f : ℂ → ℂ) (C : ZMod p → Set ℂ) (E : Set ℂ) (U : Bool → Set ℂ) (s : ZMod p → Bool) : Prop where
  cont : Continuous f
  isOpen : ∀ σ, IsOpen (U σ)
  disj : Disjoint (U true) (U false)
  cover : ∀ z, f z ∉ E ↔ ∃ σ, z ∈ U σ
  image : ∀ a, f '' C a = C (a + 1)
  inj : Function.Injective C
  nonempty : ∀ a, (C a).Nonempty
  off : ∀ a, a ≠ 1 → Disjoint (C a) E
  side : ∀ a, a ≠ 0 → C a ⊆ U (s a)

/-- An arc from the island `I` to the island `J`; only the connectedness matters. -/
def Joins (e I J : Set ℂ) : Prop := e.Nonempty ∧ IsPreconnected e ∧ IsPreconnected (e ∪ I) ∧ IsPreconnected (e ∪ J)

/-- The islands of the time `T`. The image of an island of the time `T + 1` is `C_1` or is off `E`. -/
def IsIsland (f : ℂ → ℂ) (C : ZMod p → Set ℂ) (E : ℕ → Set ℂ) : ℕ → Set ℂ → Prop
  | 0, I => ∃ a, I = C a
  | T + 1, I => I.Nonempty ∧ IsIsland f C E T (f '' I) ∧ (f '' I = C 1 ∨ Disjoint (f '' I) (E T))

/-- The arcs whose images avoid `E` up to the time `T`. -/
def Avoids (f : ℂ → ℂ) (E : ℕ → Set ℂ) : ℕ → Set ℂ → Prop
  | 0, _ => True
  | T + 1, e => Disjoint (f '' e) (E T) ∧ Avoids f E T (f '' e)

/-- Arcs one after the other between islands of the time `T`. -/
inductive Trail (f : ℂ → ℂ) (C : ZMod p → Set ℂ) (E : ℕ → Set ℂ) (T : ℕ) : Set ℂ → Set ℂ → List (Set ℂ) → Prop
  | nil (I : Set ℂ) : Trail f C E T I I []
  | cons {I J K e : Set ℂ} {l : List (Set ℂ)} : Joins e I J → Avoids f E T e → IsIsland f C E T J → Trail f C E T J K l → Trail f C E T I K (e :: l)

/-- The address of an arc. -/
def HasAddress (f : ℂ → ℂ) (C : ZMod p → Set ℂ) (U : ℕ → Bool → Set ℂ) : ℕ → Set ℂ → Address p → Prop
  | 0, e, w => w.1 = [] ∧ Joins e (C w.2.1) (C w.2.2)
  | T + 1, e, w => ∃ σ w', w = onSide σ w' ∧ e ⊆ U T σ ∧ HasAddress f C U T (f '' e) w'

variable {f : ℂ → ℂ} {C : ZMod p → Set ℂ} {E : ℕ → Set ℂ} {U : ℕ → Bool → Set ℂ} {s : ℕ → ZMod p → Bool}

lemma Joins.image (hf : Continuous f) {e I J : Set ℂ} (h : Joins e I J) : Joins (f '' e) (f '' I) (f '' J) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0.image f, h1.image f hf.continuousOn, ?_, ?_⟩
  · rw [← image_union]; exact h2.image f hf.continuousOn
  · rw [← image_union]; exact h3.image f hf.continuousOn

lemma Trail.append {T : ℕ} {I J K : Set ℂ} {l l' : List (Set ℂ)} (h : Trail f C E T I J l) (h' : Trail f C E T J K l') : Trail f C E T I K (l ++ l') := by
  induction h with
  | nil => exact h'
  | cons h1 h2 h3 _ ih => exact .cons h1 h2 h3 (ih h')

namespace Sides

section

variable {E : Set ℂ} {U : Bool → Set ℂ} {s : ZMod p → Bool} (H : Sides f C E U s)

include H

/-- A connected set whose image is off `E` is on one side. -/
lemma one_side {A : Set ℂ} (hA : IsPreconnected A) (hd : Disjoint (f '' A) E) : ∃ σ, A ⊆ U σ := by
  have hsub : A ⊆ U true ∪ U false := fun z hz => by
    obtain ⟨σ, hσ⟩ := (H.cover z).1 (disjoint_left.1 hd (mem_image_of_mem f hz))
    cases σ
    · exact .inr hσ
    · exact .inl hσ
  rcases hA.subset_or_subset (H.isOpen _) (H.isOpen _) H.disj hsub with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, h⟩

lemma side_unique {A : Set ℂ} (hne : A.Nonempty) {σ τ : Bool} (h : A ⊆ U σ) (h' : A ⊆ U τ) : σ = τ := by
  obtain ⟨z, hz⟩ := hne
  cases σ <;> cases τ
  · rfl
  · exact absurd (h hz) (disjoint_left.1 H.disj (h' hz))
  · exact absurd (h' hz) (disjoint_left.1 H.disj (h hz))
  · rfl

end

variable (H : ∀ T, Sides f C (E T) (U T) (s T))

include H

/-- **The step**: a part of the trail that has already been followed on the side `σ`, and the rest. -/
lemma runs {T : ℕ} (ih : ∀ a b l, Trail f C E T (C a) (C b) l → ∃ W, List.Forall₂ (HasAddress f C U T) l W ∧ IsWalk s T a b W) {I K : Set ℂ} {l : List (Set ℂ)} (h : Trail f C E (T + 1) I K l) {b : ZMod p} (hK : K = C b) :
    ∀ (i : ZMod p) (σ : Bool) (m : List (Set ℂ)), (f '' I = C 1 ∨ I.Nonempty ∧ I ⊆ U T σ) → Trail f C E T (C i) (f '' I) (m.map (f '' ·)) → (∀ e ∈ m, e ⊆ U T σ) →
      ∃ τ W, (b = 0 ∨ τ = s T b) ∧ List.Forall₂ (HasAddress f C U (T + 1)) (m ++ l) W ∧ Runs (IsWalk s T) σ i τ (b + 1) W := by
  -- the addresses of the first part
  have key : ∀ (j k : ZMod p) (σ : Bool) (m : List (Set ℂ)), Trail f C E T (C j) (C k) (m.map (f '' ·)) → (∀ e ∈ m, e ⊆ U T σ) → ∃ W, List.Forall₂ (HasAddress f C U (T + 1)) m (W.map (onSide σ)) ∧ IsWalk s T j k W := fun j k σ m h1 h2 => by
    obtain ⟨W, h3, h4⟩ := ih _ _ _ h1
    refine ⟨W, ?_, h4⟩
    rw [List.forall₂_map_left_iff] at h3
    rw [List.forall₂_map_right_iff]
    clear h1 h4
    induction h3 with
    | nil => exact .nil
    | cons h5 _ ih' => exact .cons ⟨σ, _, rfl, h2 _ (by simp), h5⟩ (ih' fun e he => h2 e (by simp [he]))
  induction h with
  | nil I =>
    intro i σ m h1 h2 h3
    subst hK
    rw [(H T).image] at h1 h2
    obtain ⟨W, h4, h5⟩ := key _ _ _ _ h2 h3
    refine ⟨σ, W.map (onSide σ), ?_, by simpa using h4, .run σ h5⟩
    by_cases hb : b = 0
    · exact .inl hb
    · right
      rcases h1 with h1 | ⟨_, h1⟩
      · exact absurd (by simpa using (H T).inj h1) hb
      · exact (H T).side_unique ((H T).nonempty b) h1 ((H T).side b hb)
  | @cons I J K e l h1 h2 h3 _ ih' =>
    intro i σ m h4 h5 h6
    -- the side of the next arc
    obtain ⟨σ', hσ'⟩ := (H T).one_side h1.2.1 h2.1
    have hJ : f '' J = C 1 ∨ J.Nonempty ∧ J ⊆ U T σ' := h3.2.2.imp_right fun h7 => by
      obtain ⟨σ'', h8⟩ := (H T).one_side h1.2.2.2 (by rw [image_union]; exact h2.1.union_left h7)
      obtain rfl := (H T).side_unique h1.1 hσ' (subset_union_left.trans h8)
      exact ⟨h3.1, subset_union_right.trans h8⟩
    have hstep : Trail f C E T (f '' I) (f '' J) [f '' e] := .cons (h1.image (H T).cont) h2.2 h3.2.1 (.nil _)
    by_cases hI : f '' I = C 1
    · -- the walk is at `C_1`
      rw [hI] at h5 hstep
      obtain ⟨W, h7, h8⟩ := key _ _ _ _ h5 h6
      obtain ⟨τ, W', h9, h10, h11⟩ := ih' hK 1 σ' [e] hJ (by simpa using hstep) (by simpa using hσ')
      exact ⟨τ, _, h9, List.rel_append h7 (by simpa using h10), .cross h8 h11⟩
    · obtain ⟨hIn, hIσ⟩ := h4.resolve_left hI
      have e1 : σ = σ' := by
        have h7 : Disjoint (f '' I) (E T) := by
          rw [disjoint_left]
          rintro _ ⟨z, hz, rfl⟩
          exact ((H T).cover z).2 ⟨σ, hIσ hz⟩
        obtain ⟨σ'', h8⟩ := (H T).one_side h1.2.2.1 (by rw [image_union]; exact h2.1.union_left h7)
        exact ((H T).side_unique hIn hIσ (subset_union_right.trans h8)).trans ((H T).side_unique h1.1 hσ' (subset_union_left.trans h8)).symm
      subst e1
      obtain ⟨τ, W', h9, h10, h11⟩ := ih' hK i σ (m ++ [e]) hJ (by rw [List.map_append]; exact h5.append (by simpa using hstep)) (by
        intro e' he'
        rcases List.mem_append.1 he' with h | h
        · exact h6 e' h
        · rw [List.mem_singleton.1 h]; exact hσ')
      exact ⟨τ, W', h9, by simpa using h10, h11⟩

/-- **The addresses of a trail form a walk.** -/
theorem isWalk (T : ℕ) (a b : ZMod p) (l : List (Set ℂ)) (h : Trail f C E T (C a) (C b) l) : ∃ W, List.Forall₂ (HasAddress f C U T) l W ∧ IsWalk s T a b W := by
  induction T generalizing a b l with
  | zero =>
    generalize hI : C a = I at h
    generalize hK : C b = K at h
    induction h generalizing a with
    | nil I =>
      obtain rfl := (H 0).inj (hI.trans hK.symm)
      exact ⟨[], .nil, Steps.nil a⟩
    | cons h1 _ h3 _ ih =>
      obtain ⟨j, rfl⟩ := h3
      obtain ⟨W, h4, h5⟩ := ih j rfl hK
      subst hI
      exact ⟨([], a, j) :: W, .cons ⟨rfl, h1⟩ h4, Steps.cons h5⟩
  | succ T ih =>
    obtain ⟨τ, W, h1, h2, h3⟩ := runs H ih h rfl (a + 1) (s T a) [] (by
      by_cases ha : a = 0
      · left; rw [(H T).image, ha, zero_add]
      · exact .inr ⟨(H T).nonempty a, (H T).side a ha⟩) (by rw [(H T).image]; exact .nil _) (by simp)
    exact ⟨W, by simpa using h2, s T a, τ, .inr rfl, h1, h3⟩

end Sides

/-- **A family of arcs that follow trails is narrow.** Every arc of `𝒯` contains disjoint arcs, each of one of the families `piece w`, where `w` is the address of the arcs of a trail from `C_a` to `C_b`. The arcs of the trail are representatives of the classes of the pieces. -/
theorem Sides.width_le [NeZero p] {s : ZMod p → Bool} (H : ∀ T, Sides f C (E T) (U T) s) {M : ENNReal} {T₀ h : ℕ} {a b : ZMod p} (hab : b - a ∉ (treeDist_visits (steady s) T₀).nextTo) {piece : Address p → Set (Set ℂ)}
    (hM : ∀ w, Waves.width {P | ∃ e, Fits e w ∧ P ∈ piece e} ≤ M) {𝒯 : Set (Set ℂ)}
    (hT : ∀ R ∈ 𝒯, Waves.IsArc R → ∃ l : List (Set ℂ × Set ℂ), Trail f C E (h * (T₀ + p)) (C a) (C b) (l.map Prod.fst) ∧ l.Pairwise (fun x y => Disjoint x.2 y.2) ∧
      ∀ x ∈ l, (∀ w, HasAddress f C U (h * (T₀ + p)) x.1 w → x.2 ∈ piece w) ∧ Waves.IsArc x.2 ∧ x.2 ⊆ R) : Waves.width 𝒯 ≤ M / (h + 1) := by
  refine width_le_of_not_flower hab hM fun R hR hR' => ?_
  obtain ⟨l, h1, h2, h3⟩ := hT R hR hR'
  obtain ⟨W, h4, h5⟩ := Sides.isWalk (s := steady s) H _ _ _ _ h1
  -- the addresses beside the pieces
  suffices h6 : ∃ l' : List (Address p × Set ℂ), l'.map Prod.fst = W ∧ l'.map Prod.snd = l.map Prod.snd ∧ ∀ x ∈ l', x.2 ∈ piece x.1 ∧ Waves.IsArc x.2 ∧ x.2 ⊆ R by
    obtain ⟨l', rfl, h7, h8⟩ := h6
    refine ⟨l', h5, ?_, h8⟩
    have h9 : (l.map Prod.snd).Pairwise Disjoint := List.pairwise_map.2 h2
    rw [← h7] at h9
    exact List.pairwise_map.1 h9
  rw [List.forall₂_map_left_iff] at h4
  clear h1 h2 h5
  induction h4 with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | @cons x w l W h5 _ ih =>
    obtain ⟨l', rfl, h7, h8⟩ := ih fun x hx => h3 x (by simp [hx])
    obtain ⟨h9, h10, h11⟩ := h3 x (by simp)
    exact ⟨(w, x.2) :: l', rfl, by simp [h7], fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ ⟨h9 w h5, h10, h11⟩) (h8 y)⟩

end MLC.Tiles
