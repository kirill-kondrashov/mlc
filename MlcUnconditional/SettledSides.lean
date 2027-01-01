import MlcUnconditional.SteadySides

/-!
# At a bush that does not separate the others all vertical arcs give the same sides

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/plans/literature_gaps.md`, "A shorter way through stage 7", point 6. No code of Kurik, no result of Jaswal.

Let `w`, `w'` be two vertical arcs at the bush `C_b`, and let `E_b`, `E_b'` consist of `C_b`, one of the arcs, and the outside. If `C_b` does not separate the other bushes, these and the arcs of the system that are not at `C_b`, or only end there, form a connected set `N` off `E_b` and `E_b'`. The lifts of `w`, `w'` at `C_1` are parts of `E`, `E'`. The sides are given by the square roots of `y - c` off `E` and off `E'`; so one has to compare two square roots.

* `IsRoot`: a continuous square root of `y - c` off `E`; `IsRoot.sign`: two of them differ by a constant sign on a connected set.
* **`root_sign`**: the sign is the same at all points near `C_1` that `F = f^r` maps to `N`. For `F` is injective near `C_1`, and there the roots at `C_1` and at `C_b` differ by a factor that is continuous on a disc.
* `Sides.root`: the root of the sides; `exists_link_of_trail`: a trail from `C_a` to `C_0` begins with a connected set off `E` that comes near the preimage of `C_1`.
* **`side_iff_of_trails`**: so all bushes that are joined with `C_0` by trails have the same relation "on one side" for `E` and for `E'`.
-/

open Set Topology
open scoped Pointwise

namespace MLC.Tiles

open MLC.Quadratic

/-! ### Signs of square roots -/

/-- A continuous square root of `y - c` off `E`. -/
structure IsRoot (c : ℂ) (E : Set ℂ) (q : ℂ → ℂ) : Prop where
  mem : c ∈ E
  cont : ContinuousOn q Eᶜ
  sq : ∀ y ∉ E, q y ^ 2 = y - c

/-- Two continuous functions with the same squares, without zeros, on a connected set differ by a constant sign. -/
lemma exists_sign {A : Set ℂ} (hA : IsPreconnected A) {q q' : ℂ → ℂ} (h : ContinuousOn q A) (h' : ContinuousOn q' A) (hsq : ∀ y ∈ A, q y ^ 2 = q' y ^ 2) (h0 : ∀ y ∈ A, q' y ≠ 0) : ∃ ρ : ℂ, ρ ^ 2 = 1 ∧ ∀ y ∈ A, q y = ρ * q' y := by
  rcases hA.eq_or_eq_neg_of_sq_eq h h' (fun y hy => hsq y hy) (fun {y} hy => h0 y hy) with h1 | h1
  · exact ⟨1, by norm_num, fun y hy => by rw [h1 hy, one_mul]⟩
  · exact ⟨-1, by norm_num, fun y hy => by rw [h1 hy]; simp⟩

lemma IsRoot.ne_zero {c : ℂ} {E : Set ℂ} {q : ℂ → ℂ} (h : IsRoot c E q) {y : ℂ} (hy : y ∉ E) : q y ≠ 0 := fun e => by
  have h1 := h.sq y hy
  rw [e, zero_pow two_ne_zero] at h1
  have h2 : y = c := sub_eq_zero.1 h1.symm
  exact hy (h2 ▸ h.mem)

/-- **The sign near `C_1`.** `q`, `q'` are roots off `E`, `E'`, and `Q`, `Q'` roots off `E_b`, `E_b'`. On `D` the map `F` changes the root by the factor `h`. If `N` is connected and off `E_b` and `E_b'`, the roots `q` and `q'` differ by one sign at all points of `D` that `F` maps to `N`. -/
theorem root_sign {c c_b : ℂ} {E E' E_b E_b' D N : Set ℂ} {q q' Q Q' F h : ℂ → ℂ} (hq : IsRoot c E q) (hq' : IsRoot c E' q') (hQ : IsRoot c_b E_b Q) (hQ' : IsRoot c_b E_b' Q') (hF : ContinuousOn F D) (hh : ContinuousOn h D)
    (hsq : ∀ y ∈ D, h y ^ 2 * (y - c) = F y - c_b) (hD : IsPreconnected (D \ E)) (hD' : IsPreconnected (D \ E')) (hE : ∀ y ∈ D, F y ∈ E_b → y ∈ E) (hE' : ∀ y ∈ D, F y ∈ E_b' → y ∈ E')
    (hN : IsPreconnected N) (hNE : Disjoint N E_b) (hNE' : Disjoint N E_b') : ∃ ρ : ℂ, ρ ^ 2 = 1 ∧ ∀ y ∈ D, F y ∈ N → y ∉ E → y ∉ E' → q y = ρ * q' y := by
  -- the factor on the ring
  have key : ∀ {E E_b : Set ℂ} {q Q : ℂ → ℂ}, IsRoot c E q → IsRoot c_b E_b Q → IsPreconnected (D \ E) → (∀ y ∈ D, F y ∈ E_b → y ∈ E) → ∃ ρ : ℂ, ρ ^ 2 = 1 ∧ ∀ y ∈ D \ E, Q (F y) = ρ * (h y * q y) := fun {E E_b q Q} hq hQ hD hE => by
    have hoff : ∀ y ∈ D \ E, F y ∉ E_b := fun y hy h' => hy.2 (hE y hy.1 h')
    have hs : ∀ y ∈ D \ E, Q (F y) ^ 2 = (h y * q y) ^ 2 := fun y hy => by rw [hQ.sq _ (hoff y hy), mul_pow, hq.sq y hy.2, hsq y hy.1]
    refine exists_sign hD (hQ.cont.comp (hF.mono sdiff_subset) hoff) ((hh.mono sdiff_subset).mul (hq.cont.mono fun y hy => hy.2)) hs fun y hy e => ?_
    have h1 := hs y hy
    rw [e, zero_pow two_ne_zero] at h1
    exact hQ.ne_zero (hoff y hy) (by simpa using h1)
  obtain ⟨ρ₁, r1, k1⟩ := key hq hQ hD hE
  obtain ⟨ρ₂, r2, k2⟩ := key hq' hQ' hD' hE'
  obtain ⟨ρ₃, r3, k3⟩ := exists_sign hN (hQ.cont.mono fun y hy => disjoint_left.1 hNE hy) (hQ'.cont.mono fun y hy => disjoint_left.1 hNE' hy) (fun y hy => by rw [hQ.sq y (disjoint_left.1 hNE hy), hQ'.sq y (disjoint_left.1 hNE' hy)]) fun y hy => hQ'.ne_zero (disjoint_left.1 hNE' hy)
  refine ⟨ρ₁ * ρ₃ * ρ₂, by rw [mul_pow, mul_pow, r1, r2, r3]; norm_num, fun y hy hyN hyE hyE' => ?_⟩
  have e1 := k1 y ⟨hy, hyE⟩
  have e2 := k2 y ⟨hy, hyE'⟩
  have e3 := k3 _ hyN
  have hne : h y ≠ 0 := fun e => by
    rw [e, zero_mul, mul_zero] at e1
    exact hQ.ne_zero (disjoint_left.1 hNE hyN) e1
  have e4 : h y * q y = h y * (ρ₁ * ρ₃ * ρ₂ * q' y) := by
    calc h y * q y = ρ₁ ^ 2 * (h y * q y) := by rw [r1, one_mul]
      _ = ρ₁ * Q (F y) := by rw [e1]; ring
      _ = ρ₁ * (ρ₃ * (ρ₂ * (h y * q' y))) := by rw [e3, e2]
      _ = _ := by ring
  exact mul_left_cancel₀ hne e4

/-- The factor `h`: near the bush `C_1` the iterate `F` is injective. -/
theorem exists_factor {c : ℂ} {D : Set ℂ} {F : ℂ → ℂ} (hD : IsOpen D) (hDs : IsSimplyConnected D) (hF : DifferentiableOn ℂ F D) (hi : InjOn F D) (hc : c ∈ D) : ∃ h : ℂ → ℂ, ContinuousOn h D ∧ ∀ y ∈ D, h y ^ 2 * (y - c) = F y - F c := by
  have h1 : DifferentiableOn ℂ (dslope F c) D := (Complex.differentiableOn_dslope (hD.mem_nhds hc)).2 hF
  obtain ⟨h, h2, h3⟩ := MLC.Foundations.Riem.exists_sqrt_of_isSimplyConnected hD hDs h1 fun y hy => by
    by_cases e : y = c
    · subst e; rw [dslope_same]; exact MLC.Foundations.Riem.deriv_ne_zero_of_injOn hD hF hi hy
    · rw [dslope_of_ne _ e, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun h => e (hi hy hc h)) (sub_ne_zero.2 e)
  refine ⟨h, h2.continuousOn, fun y hy => ?_⟩
  rw [h3 y hy, mul_comm, ← smul_eq_mul, sub_smul_dslope]

/-! ### Back to the sides -/

variable {p : ℕ} {c : ℂ} {C : ZMod p → Set ℂ} {E E' : Set ℂ} {U U' : Bool → Set ℂ} {s s' : ZMod p → Bool}

/-- The root that gives the sides. -/
noncomputable def sideRoot (c : ℂ) (U : Bool → Set ℂ) : ℂ → ℂ := Function.invFunOn (fc c) (U true)

lemma range_fc (c : ℂ) : range (fc c) = univ := by
  refine eq_univ_of_forall fun w => ?_
  obtain ⟨z, hz⟩ := IsSquare.exists_sq (w - c) (IsAlgClosed.isSquare (w - c))
  exact ⟨z, by rw [fc_eq, ← hz]; ring⟩

section

variable (H : Sides (fc c) C E U s) (F : Fold (fc c) E U)

include H F

lemma Sides.isRoot : IsRoot c E (sideRoot c U) := by
  have h1 := H.image_side F (by rw [range_fc]; exact subset_univ _) true
  have hd : Differentiable ℂ (fc c) := by
    have : fc c = fun z => z ^ 2 + c := funext fun z => fc_eq c z
    rw [this]; fun_prop
  refine ⟨by simpa [fc_eq] using F.zero, ?_, fun y hy => ?_⟩
  · rw [← h1]; exact (hd.differentiableOn.invFunOn (H.isOpen true) (F.inj true)).continuousOn
  · have h2 : fc c (sideRoot c U y) = y := Function.invFunOn_eq (by rw [← mem_image, h1]; exact hy)
    rw [fc_eq] at h2
    linear_combination h2

lemma Sides.root_eq {σ : Bool} {z : ℂ} (hz : z ∈ U σ) : sideRoot c U (fc c z) = bif σ then z else -z := by
  cases σ
  · have h1 : -z ∈ U true := H.neg_side F (singleton_subset_iff.2 hz) (show -z ∈ -({z} : Set ℂ) by simp)
    rw [← F.even z]
    exact (F.inj true).leftInvOn_invFunOn h1
  · exact (F.inj true).leftInvOn_invFunOn hz

end

/-- `C_a` is joined off the preimages of `E` and `E'` with a point that is mapped into `G`. -/
def Reaches (c : ℂ) (E E' G A : Set ℂ) : Prop := ∃ W : Set ℂ, IsPreconnected W ∧ A ⊆ W ∧ Disjoint (fc c '' W) (E ∪ E') ∧ ∃ z ∈ W, fc c z ∈ G

/-- One sign of the roots on `G` gives one relation for all bushes that reach `G`. -/
theorem side_iff_of_sign (H : Sides (fc c) C E U s) (F : Fold (fc c) E U) (H' : Sides (fc c) C E' U' s') (F' : Fold (fc c) E' U') {G : Set ℂ} {ρ : ℂ} (hG : ∀ y ∈ G, y ∉ E → y ∉ E' → sideRoot c U y = ρ * sideRoot c U' y)
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hra : Reaches c E E' G (C a)) (hrb : Reaches c E E' G (C b)) : s a = s b ↔ s' a = s' b := by
  have key : ∀ x : ZMod p, x ≠ 0 → Reaches c E E' G (C x) → ∃ z : ℂ, z ≠ 0 ∧ (bif s x then z else -z) = ρ * (bif s' x then z else -z) := fun x hx ⟨W, h1, h2, h3, z, hz, hzG⟩ => by
    obtain ⟨d1, d2⟩ := disjoint_union_right.1 h3
    obtain ⟨τ, hτ⟩ := H.one_side h1 d1
    obtain ⟨τ', hτ'⟩ := H'.one_side h1 d2
    have e1 := H.side_unique (H.nonempty x) (H.side x hx) (h2.trans hτ)
    have e2 := H'.side_unique (H'.nonempty x) (H'.side x hx) (h2.trans hτ')
    have n1 := (H.cover z).2 ⟨τ, hτ hz⟩
    have n2 := (H'.cover z).2 ⟨τ', hτ' hz⟩
    have h4 := hG _ hzG n1 n2
    rw [H.root_eq F (hτ hz), H'.root_eq F' (hτ' hz)] at h4
    exact ⟨z, fun e => n1 (by rw [e]; exact F.zero), by rw [e1, e2]; exact h4⟩
  obtain ⟨z, hz, h1⟩ := key a ha hra
  obtain ⟨w, hw, h2⟩ := key b hb hrb
  have n1 : ∀ z : ℂ, z ≠ 0 → z ≠ -z := fun z hz e => hz (self_eq_neg.1 e)
  -- the sign is determined by one bush
  have hs : ∀ (x : ZMod p) (z : ℂ), z ≠ 0 → (bif s x then z else -z) = ρ * (bif s' x then z else -z) → (s x = s' x ↔ ρ = 1) := fun x z hz h => by
    have e1 : ρ * z = z → ρ = 1 := fun e => mul_right_cancel₀ hz (by rw [e, one_mul])
    generalize s x = u at *
    generalize s' x = v at *
    cases u <;> cases v <;> simp only [Bool.cond_true, Bool.cond_false] at h
    · exact iff_of_true rfl (e1 (by simpa using h.symm))
    · exact iff_of_false (by simp) fun e => n1 z hz (by rw [e, one_mul] at h; exact h.symm)
    · exact iff_of_false (by simp) fun e => n1 z hz (by rw [e, one_mul] at h; exact h)
    · exact iff_of_true rfl (e1 h.symm)
  have h3 := (hs a z hz h1).trans (hs b w hw h2).symm
  revert h3
  cases s a <;> cases s b <;> cases s' a <;> cases s' b <;> simp

/-! ### Trails -/

/-- **The beginning of a trail**: up to the first island over `C_1` it is a connected set `W` off the preimage of `E`; it contains the arc `e` that ends at this island. `A` is what has already been followed. -/
theorem exists_link_of_trail {f : ℂ → ℂ} {E : ℕ → Set ℂ} {T : ℕ} {I K : Set ℂ} {l : List (Set ℂ)} (h : Trail f C E (T + 1) I K l) (hK : f '' K = C 1) (hI : f '' I ≠ C 1) (hIn : I.Nonempty) {A : Set ℂ} (hA : IsPreconnected A) (hIA : I ⊆ A) (hAE : Disjoint (f '' A) (E T)) :
    ∃ W e J, IsPreconnected W ∧ A ⊆ W ∧ Disjoint (f '' W) (E T) ∧ e ∈ l ∧ e ⊆ W ∧ e.Nonempty ∧ IsPreconnected (e ∪ J) ∧ f '' J = C 1 := by
  induction h generalizing A with
  | nil => exact absurd hK hI
  | @cons I J K e l h1 h2 h3 _ ih =>
    obtain ⟨x, hx⟩ := h1.1
    obtain ⟨i, hi⟩ := hIn
    have h4 : IsPreconnected (A ∪ (e ∪ I)) := hA.union i (hIA hi) (.inr hi) h1.2.2.1
    have h5 : Disjoint (f '' (A ∪ (e ∪ I))) (E T) := by
      rw [image_union, image_union]
      exact hAE.union_left (h2.1.union_left (hAE.mono_left (image_mono hIA)))
    by_cases hJ : f '' J = C 1
    · exact ⟨A ∪ (e ∪ I), e, J, h4, subset_union_left, h5, by simp, fun z hz => .inr (.inl hz), h1.1, h1.2.2.2, hJ⟩
    · have hJE := h3.2.2.resolve_left hJ
      obtain ⟨W, e', J', w1, w2, w3, w4, w5⟩ := ih hK hJ h3.1 (A := (A ∪ (e ∪ I)) ∪ (e ∪ J)) (h4.union x (.inr (.inl hx)) (.inl hx) h1.2.2.2) (fun z hz => .inr (.inr hz)) (by
        rw [image_union, image_union f e J]
        exact h5.union_left (h2.1.union_left hJE))
      exact ⟨W, e', J', w1, fun z hz => w2 (.inl (.inl hz)), w3, List.mem_cons_of_mem _ w4, w5⟩

/-- An arc that ends at `C_1` meets every open set around it. -/
lemma meets_of_touch {A K D : Set ℂ} (hAK : IsPreconnected (A ∪ K)) (hA : A.Nonempty) (hKn : K.Nonempty) (hK : IsClosed K) (hd : Disjoint A K) (hD : IsOpen D) (hKD : K ⊆ D) : (A ∩ D).Nonempty := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨k, hk⟩ := hKn
  obtain ⟨z, hz, h1, h2⟩ := hAK _ _ hK.isOpen_compl hD (fun z hz => (em (z ∈ K)).elim (fun h => .inr (hKD h)) .inl) ⟨x, .inl hx, disjoint_left.1 hd hx⟩ ⟨k, .inr hk, hKD hk⟩
  exact ⟨z, hz.resolve_right h1, h2⟩

/-- **At a bush that does not separate the others all vertical arcs give the same sides.** `E`, `E'` contain lifts at `C_1` of two vertical arcs, and `ρ` is the sign of `root_sign`, for the points near `C_1` that `F` maps to the connected set `N`. The bushes `C_a`, `C_b` are joined with `C_0` by trails whose arcs are mapped into `N`. -/
theorem side_iff_of_trails (H : Sides (fc c) C E U s) (Φ : Fold (fc c) E U) (H' : Sides (fc c) C E' U' s') (Φ' : Fold (fc c) E' U') {D N : Set ℂ} {F : ℂ → ℂ} (hD : IsOpen D) (h1D : C 1 ⊆ D) (hC : IsClosed (C 1)) (h1E : C 1 ⊆ E) (hconn : ∀ a, IsPreconnected (C a)) {ρ : ℂ}
    (hρ : ∀ y ∈ D, F y ∈ N → y ∉ E → y ∉ E' → sideRoot c U y = ρ * sideRoot c U' y) {T : ℕ} {G : ℕ → Set ℂ} (hG : G T = E ∪ E') (h1 : ∀ a, a ≠ 1 → Disjoint (C a) (G T))
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) {l l' : List (Set ℂ)} (hl : Trail (fc c) C G (T + 1) (C a) (C 0) l) (hl' : Trail (fc c) C G (T + 1) (C b) (C 0) l') (hlN : ∀ e ∈ l, F '' (fc c '' e) ⊆ N) (hlN' : ∀ e ∈ l', F '' (fc c '' e) ⊆ N) : s a = s b ↔ s' a = s' b := by
  have key : ∀ (x : ZMod p) (l : List (Set ℂ)), x ≠ 0 → Trail (fc c) C G (T + 1) (C x) (C 0) l → (∀ e ∈ l, F '' (fc c '' e) ⊆ N) → Reaches c E E' {y ∈ D | F y ∈ N} (C x) := fun x l hx hl hN => by
    have hx1 : x + 1 ≠ 1 := fun e => hx (by simpa using e)
    obtain ⟨W, e, J, w1, w2, w3, w4, w5, w6, w7, w8⟩ := exists_link_of_trail hl (by rw [H.image, zero_add]) (by rw [H.image]; exact fun e => hx1 (H.inj e)) (H.nonempty x) (hconn x) Subset.rfl (by rw [H.image]; exact h1 _ hx1)
    have h2 : IsPreconnected (fc c '' e ∪ C 1) := by rw [← w8, ← image_union]; exact w7.image _ H.cont.continuousOn
    have h3 : Disjoint (fc c '' e) (C 1) := (w3.mono_left (image_mono w5)).mono_right (by rw [hG]; exact h1E.trans subset_union_left)
    obtain ⟨_, ⟨z, hz, rfl⟩, hzD⟩ := meets_of_touch h2 (w6.image _) (H.nonempty 1) hC h3 hD h1D
    exact ⟨W, w1, w2, by rw [← hG]; exact w3, z, w5 hz, hzD, hN e w4 (mem_image_of_mem _ (mem_image_of_mem _ hz))⟩
  exact side_iff_of_sign H Φ H' Φ' (G := {y ∈ D | F y ∈ N}) (fun y hy => hρ y hy.1 hy.2) ha hb (key a l ha hl hlN) (key b l' hb hl' hlN')

end MLC.Tiles
