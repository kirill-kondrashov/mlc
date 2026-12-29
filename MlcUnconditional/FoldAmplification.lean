import MlcUnconditional.Folds

/-!
# Linear amplification for a quadratic-like map

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 6, "Vertical part of linear amplification", for quadratic-like maps in the form of a fold. No code of Kurik, no result of Jaswal.

* `exists_piece_fold`, `exists_pieces_fold`: the simply connected pieces of the preimages.
* **`amplification_fold`**: the statement of `amplification_fc` for the tower of a fold.
-/

open Set Metric Filter Topology
open scoped ENNReal

namespace MLC.Covering

open MLC.Quadratic MLC.Foundations.Riem MLC.Waves

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ}

lemma encard_fibre_fold_le (S : Set ℂ) (w : ℂ) : {z | z ∈ S ∧ fold ω c z = w}.encard ≤ (2 : ℕ) := by
  have h1 : ω '' {z | z ∈ S ∧ fold ω c z = w} ⊆ {z | z ∈ ω '' S ∧ fc c z = w} := by
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨z, h1, rfl⟩, h2⟩
  rw [← ω.injective.encard_image]
  exact (encard_le_encard h1).trans (encard_fibre_on_le _ w)

/-- **One piece of the preimage under a fold.** -/
theorem exists_piece_fold {O S : Set ℂ} (hO : IsOpen O) (hOs : IsSimplyConnected O) (hOb : Bornology.IsBounded O) (hS : IsPreconnected S) (hSO : MapsTo (fold ω c) S O) [Decidable (c ∈ O)] :
    ∃ O' : Set ℂ, IsOpen O' ∧ IsSimplyConnected O' ∧ Bornology.IsBounded O' ∧ S ⊆ O' ∧ MapsTo (fold ω c) O' O ∧ (∀ K ⊆ O, IsCompact K → IsCompact (O' ∩ fold ω c ⁻¹' K)) ∧ ∀ w : ℂ, {z | z ∈ O' ∧ fold ω c z = w}.encard ≤ (if c ∈ O then 2 else 1 : ℕ) := by
  obtain ⟨O', b1, b2, b3, b4, b5, b6, b7⟩ := exists_piece_step (c := c) hO hOs hOb (hS.image ω ω.continuous.continuousOn) (by rintro _ ⟨z, hz, rfl⟩; exact hSO hz)
  have hm : MapsTo (fold ω c) (ω ⁻¹' O') O := fun z hz => b5 hz
  refine ⟨ω ⁻¹' O', b1.preimage ω.continuous, (ω.isSimplyConnected_preimage).2 b2, ?_, fun z hz => b4 ⟨z, hz, rfl⟩, hm, fun K hK hKc => ?_, fun w => ?_⟩
  · exact (isCompact_preimage_fold hOb.isCompact_closure).isBounded.subset fun z hz => subset_closure (hm hz)
  · have e : ω ⁻¹' O' ∩ fold ω c ⁻¹' K = ω.symm '' (O' ∩ fc c ⁻¹' K) := by
      ext z; constructor
      · exact fun hz => ⟨ω z, hz, ω.symm_apply_apply z⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨by show ω (ω.symm y) ∈ O'; rw [ω.apply_symm_apply]; exact hy.1, by show fc c (ω (ω.symm y)) ∈ K; rw [ω.apply_symm_apply]; exact hy.2⟩
    rw [e]; exact (b6 K hK hKc).image ω.symm.continuous
  · refine le_trans ?_ (b7 w)
    rw [← ω.injective.encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩

open Classical in
/-- **The pieces of the iterated preimages.** -/
theorem exists_pieces_fold (m : ℕ) {S : ℕ → Set ℂ} (hS : ∀ k, IsPreconnected (S k)) (hSm : ∀ k, MapsTo (fold ω c) (S k) (S (k + 1))) {O : Set ℂ} (hO : IsOpen O) (hOs : IsSimplyConnected O) (hOb : Bornology.IsBounded O) (hSO : S m ⊆ O) :
    ∃ U : ℕ → Set ℂ, U m = O ∧ (∀ k ≤ m, IsOpen (U k) ∧ IsSimplyConnected (U k) ∧ Bornology.IsBounded (U k) ∧ S k ⊆ U k) ∧ ∀ k < m, MapsTo (fold ω c) (U k) (U (k + 1)) ∧ (∀ K ⊆ U (k + 1), IsCompact K → IsCompact (U k ∩ fold ω c ⁻¹' K)) ∧ ∀ w : ℂ, {z | z ∈ U k ∧ fold ω c z = w}.encard ≤ (if c ∈ U (k + 1) then 2 else 1 : ℕ) := by
  induction m generalizing S with
  | zero => exact ⟨fun _ => O, rfl, fun k hk => ⟨hO, hOs, hOb, by obtain rfl := Nat.le_zero.1 hk; exact hSO⟩, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ m ih =>
    obtain ⟨U, h1, h2, h3⟩ := ih (S := fun k => S (k + 1)) (fun k => hS _) (fun k => hSm _) hSO
    obtain ⟨a1, a2, a3, a4⟩ := h2 0 (Nat.zero_le _)
    obtain ⟨O', b1, b2, b3, b4, b5, b6, b7⟩ := exists_piece_fold a1 a2 a3 (hS 0) ((hSm 0).mono_right a4)
    refine ⟨fun k => Nat.casesOn k O' U, h1, fun k hk => ?_, fun k hk => ?_⟩
    · cases k with
      | zero => exact ⟨b1, b2, b3, b4⟩
      | succ k => exact h2 k (by omega)
    · cases k with
      | zero => exact ⟨b5, b6, b7⟩
      | succ k => exact h3 k (by omega)

/-- **The vertical part of linear amplification for a cycle of bushes.** -/
theorem amplification_fold : ∃ K : ℝ, 0 < K ∧ ∀ (p : ℕ) [NeZero p] (ω : ℂ ≃ₜ ℂ) (c : ℂ) (D : Set ℂ) (C O : ZMod p → Set ℂ), FoldTower ω c D →
    (∀ a, IsPreconnected (C a)) → (∀ a, MapsTo (fold ω c) (C a) (C (a + 1))) → (∀ j : ℕ, (fold ω c)^[j] (ω.symm 0) ∈ C j) →
    (∀ a, IsOpen (O a) ∧ IsSimplyConnected (O a) ∧ C a ⊆ O a ∧ O a ⊆ D) → (∀ a b, a ≠ b → Disjoint (O a) (O b)) →
    ∀ (m : ℕ) (W w ε : ℝ), 0 ≤ W → 0 < ε → ε ≤ 1 → K / ε ≤ w → cap (⋃ a, C a) D < ENNReal.ofReal W → (∀ a, cap (C a) (O a) < ENNReal.ofReal w) →
    ENNReal.ofReal (ε * ((p : ℝ) * w)) ≤ ∑ a, cap (C a) ((fold ω c)^[m] ⁻¹' D) → ε ^ 2 * ((p : ℝ) * w) ≤ K * 4 ^ (m / p) * (W + m) := by
  classical
  obtain ⟨K, hK, H⟩ := amplification
  refine ⟨4 * K, by positivity, fun p _ ω c D C O T hC hCm hcrit hO hOd m W w ε hW hε hε1 hw hWc hwc hsum => ?_⟩
  have hCn : ∀ a, (C a).Nonempty := fun a => ⟨_, by have := hcrit a.val; rwa [ZMod.natCast_zmod_val] at this⟩
  -- the domains
  set V : ℕ → Set ℂ := fun k => (fold ω c)^[m - k] ⁻¹' D with hV
  have hVs : ∀ k < m, V k = fold ω c ⁻¹' V (k + 1) := fun k hk => by
    show (fold ω c)^[m - k] ⁻¹' D = fold ω c ⁻¹' ((fold ω c)^[m - (k + 1)] ⁻¹' D)
    rw [show m - k = (m - (k + 1)) + 1 by omega, Function.iterate_succ, preimage_comp]
  have hVk : ∀ k ≤ m, IsOpen (V k) ∧ IsSimplyConnected (V k) ∧ Bornology.IsBounded (V k) := fun k _ => ⟨T.isOpen_disc (m - k), T.isSimplyConnected (m - k), T.bounded_disc (m - k)⟩
  have hφ : ∀ k, ∃ φ : ℂ → ℂ, k ≤ m → IsConformalOntoDisc (V k) φ := fun k => by
    by_cases hk : k ≤ m
    · obtain ⟨h1, h2, h3⟩ := hVk k hk
      obtain ⟨φ, a1, a2, a3, -⟩ := riemann_mapping h1 h2 (fun e => NormedSpace.unbounded_univ ℝ ℂ (e ▸ h3)) h2.nonempty.some_mem
      exact ⟨φ, fun _ => ⟨a1, a2, a3⟩⟩
    · exact ⟨id, fun h => absurd h hk⟩
  choose φ hφ using hφ
  -- the pieces
  have hP := fun a : ZMod p => exists_pieces_fold (ω := ω) (c := c) m (S := fun k => C (a + k)) (fun k => hC _) (fun k => by have := hCm (a + k); rwa [add_assoc, ← Nat.cast_succ] at this) (hO (a + m)).1 (hO (a + m)).2.1 (T.bounded.subset (hO (a + m)).2.2.2) (hO (a + m)).2.2.1
  choose U u1 u2 u3 using hP
  -- a piece at the level `k + 1` that contains the critical value
  have hUO : ∀ a, ∀ i ≤ m, ∀ z ∈ U a (m - i), (fold ω c)^[i] z ∈ O (a + m) := fun a i => by
    induction i with
    | zero => intro _ z hz; rw [Nat.sub_zero, u1] at hz; exact hz
    | succ i ih =>
      intro hi z hz
      have h1 := (u3 a (m - (i + 1)) (by omega)).1 hz
      rw [show m - (i + 1) + 1 = m - i by omega] at h1
      rw [Function.iterate_succ_apply]; exact ih (by omega) _ h1
  have hvis : ∀ a, ∀ k < m, c ∈ U a (k + 1) → a + (k : ZMod p) = 0 := fun a k hk hc => by
    have h1 := hUO a (m - (k + 1)) (by omega) c (by rwa [show m - (m - (k + 1)) = k + 1 by omega])
    have h2 := (hO _).2.2.1 (hcrit (m - (k + 1) + 1))
    rw [Function.iterate_succ_apply, fold_crit] at h2
    by_contra hne
    refine disjoint_left.1 (hOd _ _ fun e => hne ?_) h1 h2
    have h3 : ((m - (k + 1) + 1 : ℕ) : ZMod p) = m - k := by rw [show m - (k + 1) + 1 = m - k by omega, Nat.cast_sub hk.le]
    rw [h3] at e
    linear_combination e
  have D' : Discs m V φ (fun _ => fold ω c) (fun k a => U a k) (fun k a => if c ∈ U a (k + 1) then 2 else 1) := by
    refine ⟨fun k hk => (hVk k hk).1, fun k hk => hφ k hk, fun k hk => ((differentiable_fc c).comp_differentiableOn (T.holo.mono fun z hz => by
        have h1 : z ∈ foldDisc ω c D (m - k) := hz
        exact T.disc_anti (show 1 ≤ m - k by omega) h1)), fun k hk z hz => by rw [hVs k hk] at hz; exact hz, fun k hk K hKV hKc => ?_, fun k _ w => encard_fibre_fold_le _ w,
      fun k hk a => (u2 a k hk).1, fun k hk a z hz => ?_, fun k hk a => (u3 a k hk).1, fun k hk a => (u3 a k hk).2.1, fun k hk a => (u3 a k hk).2.2, fun a b hab => ?_⟩
    · rw [hVs k hk, inter_eq_right.2 (preimage_mono hKV)]; exact isCompact_preimage_fold hKc
    · have := hUO a (m - k) (by omega) z (by rwa [show m - (m - k) = k by omega])
      exact (hO _).2.2.2 this
    · show Disjoint (U a m) (U b m)
      rw [u1, u1]; exact hOd _ _ fun e => hab (add_right_cancel e)
  have hdeg : ∀ a : ZMod p, ∀ k ≤ m, ∏ j ∈ Finset.range k, (if c ∈ U a (j + 1) then 2 else 1) ≤ 2 ^ (m / p + 1) := fun a k hk => by
    refine le_trans (Finset.prod_le_prod fun j hj => ?_) ((prod_visits_le a k).trans (Nat.pow_le_pow_right (by norm_num) (by gcongr)))
    have hjk : j < m := (Finset.mem_range.1 hj).trans_le hk
    by_cases h1 : c ∈ U a (j + 1)
    · rw [ite_eq_left h1, ite_eq_left (hvis a j hjk h1)]
    · rw [ite_eq_right h1]; split_ifs <;> norm_num
  have hshift : ⋃ a, C (a + m) = ⋃ a, C a := (Equiv.addRight (m : ZMod p)).surjective.iUnion_comp C
  have key := H (ZMod p) m V φ (fun _ => fold ω c) (fun k a => U a k) _ D' (fun k a => C (a + k)) (2 ^ (m / p + 1)) (fun k hk a => (u2 a k hk).2.2.2) (fun k _ a => by have := hCm (a + k); rwa [add_assoc, ← Nat.cast_succ] at this)
    (fun a => hC _) (fun a => hCn _) hdeg W w ε hW hε hε1 (le_trans (by gcongr; linarith) hw) (by rw [hshift]; simpa [hV] using hWc) (fun a => by show cap (C (a + m)) (U a m) < _; rw [u1]; exact hwc _) (by rw [ZMod.card]; simpa [hV] using hsum)
  rw [ZMod.card] at key
  refine key.trans (le_of_eq ?_)
  push_cast
  rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring

end MLC.Covering
