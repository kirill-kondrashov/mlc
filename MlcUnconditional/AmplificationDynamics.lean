import MlcUnconditional.Amplification
import MlcUnconditional.Levels
import Mlc.Research.RenormalizationPeriod

/-!
# The vertical part of linear amplification for a cycle of bushes

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 6. No code of Kurik, no result of Jaswal.

Let `C a`, `a : ZMod p`, be connected sets with `f_c (C a) ⊆ C (a + 1)` that contain the critical orbit, `f_c^j(0) ∈ C j`, in disjoint simply connected domains `O a` in a disc `D`.

* **`exists_piece_step`**: a connected set over a simply connected domain `O` is in a simply connected piece of `f_c⁻¹ O`, on which `f_c` is proper of degree `2` if `c ∈ O`, and injective if not.
* `exists_pieces`: so the pieces can be pulled back any number of times.
* **`amplification_fc`**: with an absolute constant `K`: if the capacities of the `C a` in `O a` are less than `w`, that of all of them in `D` is less than `W`, `w ≥ K / ε`, and the capacities of the `C a` in `f_c^{-m}(D)` are together at least `ε p w`, then `ε² p w ≤ K 4 ^ (m / p) (W + m)`.
-/

open Set Metric Filter Topology
open scoped ENNReal

namespace MLC.Covering

open MLC.Quadratic MLC.Foundations.Riem

variable {c : ℂ}

lemma isCompact_preimage_fc {K : Set ℂ} (hK : IsCompact K) : IsCompact (fc c ⁻¹' K) := by
  refine isCompact_of_isClosed_isBounded (hK.isClosed.preimage (continuous_fc c)) ?_
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨R + ‖c‖ + 1, fun z hz => ?_⟩
  have h1 : ‖z ^ 2‖ ≤ R + ‖c‖ := by
    have h2 : z ^ 2 = fc c z - c := by rw [fc_eq]; ring
    rw [h2]; exact (norm_sub_le _ _).trans (by linarith [hR _ hz])
  rw [norm_pow] at h1
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]

lemma encard_fibre_fc_le (w : ℂ) : {z | fc c z = w}.encard ≤ (2 : ℕ) := by simpa using encard_iterate_le c 1 w

lemma encard_fibre_on_le (A : Set ℂ) (w : ℂ) : {z | z ∈ A ∧ fc c z = w}.encard ≤ (2 : ℕ) := by
  have h : {z | z ∈ A ∧ fc c z = w} ⊆ {z | fc c z = w} := fun z hz => hz.2
  exact (encard_le_encard h).trans (encard_fibre_fc_le w)

/-- The preimage of a bounded simply connected domain that contains the critical value. -/
lemma exists_conf_preimage {D : Set ℂ} (hD : IsOpen D) (hDs : IsSimplyConnected D) (hDb : Bornology.IsBounded D) (hc : c ∈ D) : ∃ ψ, IsConformalOntoDisc (fc c ⁻¹' D) ψ := by
  obtain ⟨φ, h1, h2, h3, h4, -⟩ := riemann_mapping hD hDs (fun e => NormedSpace.unbounded_univ ℝ ℂ (e ▸ hDb)) hc
  exact exists_isConformalOntoDisc_preimage hD ⟨h1, h2, h3⟩ hc h4

lemma isBounded_preimage_fc {D : Set ℂ} (hDb : Bornology.IsBounded D) : Bornology.IsBounded (fc c ⁻¹' D) :=
  (isCompact_preimage_fc hDb.isCompact_closure).isBounded.subset (preimage_mono subset_closure)

/-- **One piece of the preimage.** -/
theorem exists_piece_step {O S : Set ℂ} (hO : IsOpen O) (hOs : IsSimplyConnected O) (hOb : Bornology.IsBounded O) (hS : IsPreconnected S) (hSO : MapsTo (fc c) S O) [Decidable (c ∈ O)] :
    ∃ O' : Set ℂ, IsOpen O' ∧ IsSimplyConnected O' ∧ Bornology.IsBounded O' ∧ S ⊆ O' ∧ MapsTo (fc c) O' O ∧ (∀ K ⊆ O, IsCompact K → IsCompact (O' ∩ fc c ⁻¹' K)) ∧ ∀ w : ℂ, {z | z ∈ O' ∧ fc c z = w}.encard ≤ (if c ∈ O then 2 else 1 : ℕ) := by
  by_cases hc : c ∈ O
  · obtain ⟨ψ, hψ⟩ := exists_conf_preimage hO hOs hOb hc
    have hOo := hO.preimage (continuous_fc c)
    refine ⟨fc c ⁻¹' O, hOo, isSimplyConnected_of_isConformalOntoDisc hOo hψ, isBounded_preimage_fc hOb, hSO, fun z hz => hz, fun K hK hKc => ?_, fun w => ?_⟩
    · rw [inter_eq_right.2 (preimage_mono hK)]; exact isCompact_preimage_fc hKc
    · rw [ite_eq_left hc]; exact encard_fibre_on_le _ w
  · -- a branch of the square root
    obtain ⟨r, hr, hr2⟩ := hasSqrtProperty_of_isSimplyConnected hO hOs (fun w => w - c) (by fun_prop) fun w hw e => hc (by rwa [← sub_eq_zero.1 e])
    have hrne : ∀ w ∈ O, r w ≠ 0 := fun w hw e => hc (by have := hr2 w hw; rw [e, zero_pow two_ne_zero] at this; rwa [← sub_eq_zero.1 this.symm])
    have key : ∀ h : ℂ → ℂ, DifferentiableOn ℂ h O → (∀ w ∈ O, h w ^ 2 = w - c) → (∀ z ∈ S, h (fc c z) = z) → ∃ O' : Set ℂ, IsOpen O' ∧ IsSimplyConnected O' ∧ Bornology.IsBounded O' ∧ S ⊆ O' ∧ MapsTo (fc c) O' O ∧ (∀ K ⊆ O, IsCompact K → IsCompact (O' ∩ fc c ⁻¹' K)) ∧ ∀ w : ℂ, {z | z ∈ O' ∧ fc c z = w}.encard ≤ (if c ∈ O then 2 else 1 : ℕ) := fun h hd h2 hS' => by
      have hf : ∀ w ∈ O, fc c (h w) = w := fun w hw => by rw [fc_eq, h2 w hw]; ring
      have hi : InjOn h O := fun x hx y hy e => by rw [← hf x hx, e, hf y hy]
      have hmaps : MapsTo (fc c) (h '' O) O := by rintro _ ⟨w, hw, rfl⟩; rw [hf w hw]; exact hw
      refine ⟨h '' O, TauCeti.isOpen_image_of_differentiableOn_of_injOn hO hd hi, TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hO hOs hd hi, (isBounded_preimage_fc hOb).subset hmaps, fun z hz => ⟨_, hSO hz, hS' z hz⟩, hmaps, fun K hK hKc => ?_, fun w => ?_⟩
      · have e : h '' O ∩ fc c ⁻¹' K = h '' K := by
          ext z; constructor
          · rintro ⟨⟨w, hw, rfl⟩, hz⟩; rw [mem_preimage, hf w hw] at hz; exact ⟨w, hz, rfl⟩
          · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hK hw, rfl⟩, by rw [mem_preimage, hf w (hK hw)]; exact hw⟩
        rw [e]; exact hKc.image_of_continuousOn (hd.continuousOn.mono hK)
      · rw [ite_eq_right hc, Nat.cast_one, encard_le_one_iff]
        rintro _ _ ⟨⟨x, hx, rfl⟩, ex⟩ ⟨⟨y, hy, rfl⟩, ey⟩
        rw [hf x hx] at ex; rw [hf y hy] at ey; rw [ex, ey]
    have hsq : ∀ z ∈ S, (r (fc c z)) ^ 2 = z ^ 2 := fun z hz => by rw [hr2 _ (hSO hz), fc_eq]; ring
    have hz0 : ∀ z ∈ S, z ≠ 0 := fun z hz e => hrne _ (hSO hz) (by have := hsq z hz; rw [e, zero_pow two_ne_zero] at this; rw [e]; exact pow_eq_zero_iff two_ne_zero |>.1 this)
    rcases hS.eq_or_eq_neg_of_sq_eq (hr.continuousOn.comp (continuous_fc c).continuousOn hSO) continuousOn_id (fun z hz => hsq z hz) (fun {z} hz => hz0 z hz) with h | h
    · exact key r hr hr2 fun z hz => h hz
    · exact key (fun w => -r w) hr.neg (fun w hw => by rw [neg_sq]; exact hr2 w hw) fun z hz => by
        have h3 : r (fc c z) = -z := h hz
        show -r (fc c z) = z
        rw [h3, neg_neg]

open Classical in
/-- **The pieces of the iterated preimages.** -/
theorem exists_pieces (m : ℕ) {S : ℕ → Set ℂ} (hS : ∀ k, IsPreconnected (S k)) (hSm : ∀ k, MapsTo (fc c) (S k) (S (k + 1))) {O : Set ℂ} (hO : IsOpen O) (hOs : IsSimplyConnected O) (hOb : Bornology.IsBounded O) (hSO : S m ⊆ O) :
    ∃ U : ℕ → Set ℂ, U m = O ∧ (∀ k ≤ m, IsOpen (U k) ∧ IsSimplyConnected (U k) ∧ Bornology.IsBounded (U k) ∧ S k ⊆ U k) ∧ ∀ k < m, MapsTo (fc c) (U k) (U (k + 1)) ∧ (∀ K ⊆ U (k + 1), IsCompact K → IsCompact (U k ∩ fc c ⁻¹' K)) ∧ ∀ w : ℂ, {z | z ∈ U k ∧ fc c z = w}.encard ≤ (if c ∈ U (k + 1) then 2 else 1 : ℕ) := by
  induction m generalizing S with
  | zero => exact ⟨fun _ => O, rfl, fun k hk => ⟨hO, hOs, hOb, by obtain rfl := Nat.le_zero.1 hk; exact hSO⟩, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ m ih =>
    obtain ⟨U, h1, h2, h3⟩ := ih (S := fun k => S (k + 1)) (fun k => hS _) (fun k => hSm _) hSO
    obtain ⟨a1, a2, a3, a4⟩ := h2 0 (Nat.zero_le _)
    obtain ⟨O', b1, b2, b3, b4, b5, b6, b7⟩ := exists_piece_step a1 a2 a3 (hS 0) ((hSm 0).mono_right a4)
    refine ⟨fun k => Nat.casesOn k O' U, h1, fun k hk => ?_, fun k hk => ?_⟩
    · cases k with
      | zero => exact ⟨b1, b2, b3, b4⟩
      | succ k => exact h2 k (by omega)
    · cases k with
      | zero => exact ⟨b5, b6, b7⟩
      | succ k => exact h3 k (by omega)

/-- The number of visits of the critical bush. -/
lemma prod_visits_le {p : ℕ} [NeZero p] (a : ZMod p) (k : ℕ) : ∏ j ∈ Finset.range k, (if a + (j : ZMod p) = 0 then 2 else 1) ≤ 2 ^ (k / p + 1) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have h1 : (Finset.range k).filter (fun j : ℕ => a + (j : ZMod p) = 0) = (Finset.range k).filter (fun j => j ≡ (-a).val [MOD p]) := by
    refine Finset.filter_congr fun j _ => ?_
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, add_comm, eq_neg_iff_add_eq_zero]
  rw [h1, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (NeZero.pos p)]
  split_ifs <;> omega

/-- **The vertical part of linear amplification for a cycle of bushes.** -/
theorem amplification_fc : ∃ K : ℝ, 0 < K ∧ ∀ (p : ℕ) [NeZero p] (c : ℂ) (D : Set ℂ) (C O : ZMod p → Set ℂ), IsOpen D → IsSimplyConnected D → Bornology.IsBounded D →
    (∀ a, IsPreconnected (C a)) → (∀ a, MapsTo (fc c) (C a) (C (a + 1))) → (∀ j : ℕ, (fc c)^[j] 0 ∈ C j) →
    (∀ a, IsOpen (O a) ∧ IsSimplyConnected (O a) ∧ C a ⊆ O a ∧ O a ⊆ D) → (∀ a b, a ≠ b → Disjoint (O a) (O b)) →
    ∀ (m : ℕ) (W w ε : ℝ), 0 ≤ W → 0 < ε → ε ≤ 1 → K / ε ≤ w → cap (⋃ a, C a) D < ENNReal.ofReal W → (∀ a, cap (C a) (O a) < ENNReal.ofReal w) →
    ENNReal.ofReal (ε * ((p : ℝ) * w)) ≤ ∑ a, cap (C a) ((fc c)^[m] ⁻¹' D) → ε ^ 2 * ((p : ℝ) * w) ≤ K * 4 ^ (m / p) * (W + m) := by
  classical
  obtain ⟨K, hK, H⟩ := amplification
  refine ⟨4 * K, by positivity, fun p _ c D C O hD hDs hDb hC hCm hcrit hO hOd m W w ε hW hε hε1 hw hWc hwc hsum => ?_⟩
  have hCn : ∀ a, (C a).Nonempty := fun a => ⟨_, by have := hcrit a.val; rwa [ZMod.natCast_zmod_val] at this⟩
  -- the domains
  set V : ℕ → Set ℂ := fun k => (fc c)^[m - k] ⁻¹' D with hV
  have hVs : ∀ k < m, V k = fc c ⁻¹' V (k + 1) := fun k hk => by
    show (fc c)^[m - k] ⁻¹' D = fc c ⁻¹' ((fc c)^[m - (k + 1)] ⁻¹' D)
    rw [show m - k = (m - (k + 1)) + 1 by omega, Function.iterate_succ, preimage_comp]
  have hcD : ∀ j, (fc c)^[j] c ∈ D := fun j => by
    have h1 := (hO _).2.2.2 ((hO _).2.2.1 (hcrit (j + 1)))
    rwa [Function.iterate_succ_apply, fc_zero_eq] at h1
  have hVall : ∀ i ≤ m, IsOpen (V (m - i)) ∧ IsSimplyConnected (V (m - i)) ∧ Bornology.IsBounded (V (m - i)) := fun i => by
    induction i with
    | zero => intro _; simpa [hV] using ⟨hD, hDs, hDb⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have e : V (m - (i + 1)) = fc c ⁻¹' V (m - i) := by rw [hVs _ (by omega), show m - (i + 1) + 1 = m - i by omega]
      have hcV : c ∈ V (m - i) := by show (fc c)^[m - (m - i)] c ∈ D; exact hcD _
      obtain ⟨ψ, hψ⟩ := exists_conf_preimage h1 h2 h3 hcV
      rw [e]
      exact ⟨h1.preimage (continuous_fc c), isSimplyConnected_of_isConformalOntoDisc (h1.preimage (continuous_fc c)) hψ, isBounded_preimage_fc h3⟩
  have hVk : ∀ k ≤ m, IsOpen (V k) ∧ IsSimplyConnected (V k) ∧ Bornology.IsBounded (V k) := fun k hk => by
    have := hVall (m - k) (by omega); rwa [show m - (m - k) = k by omega] at this
  have hφ : ∀ k, ∃ φ : ℂ → ℂ, k ≤ m → IsConformalOntoDisc (V k) φ := fun k => by
    by_cases hk : k ≤ m
    · obtain ⟨h1, h2, h3⟩ := hVk k hk
      obtain ⟨φ, a1, a2, a3, -⟩ := riemann_mapping h1 h2 (fun e => NormedSpace.unbounded_univ ℝ ℂ (e ▸ h3)) h2.nonempty.some_mem
      exact ⟨φ, fun _ => ⟨a1, a2, a3⟩⟩
    · exact ⟨id, fun h => absurd h hk⟩
  choose φ hφ using hφ
  -- the pieces
  have hP := fun a : ZMod p => exists_pieces (c := c) m (S := fun k => C (a + k)) (fun k => hC _) (fun k => by have := hCm (a + k); rwa [add_assoc, ← Nat.cast_succ] at this) (hO (a + m)).1 (hO (a + m)).2.1 (hDb.subset (hO (a + m)).2.2.2) (hO (a + m)).2.2.1
  choose U u1 u2 u3 using hP
  -- a piece at the level `k + 1` that contains the critical value
  have hUO : ∀ a, ∀ i ≤ m, ∀ z ∈ U a (m - i), (fc c)^[i] z ∈ O (a + m) := fun a i => by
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
    rw [Function.iterate_succ_apply, fc_zero_eq] at h2
    by_contra hne
    refine disjoint_left.1 (hOd _ _ fun e => hne ?_) h1 h2
    have h3 : ((m - (k + 1) + 1 : ℕ) : ZMod p) = m - k := by rw [show m - (k + 1) + 1 = m - k by omega, Nat.cast_sub hk.le]
    rw [h3] at e
    linear_combination e
  have D' : Discs m V φ (fun _ => fc c) (fun k a => U a k) (fun k a => if c ∈ U a (k + 1) then 2 else 1) := by
    refine ⟨fun k hk => (hVk k hk).1, fun k hk => hφ k hk, fun k _ => (differentiable_fc c).differentiableOn, fun k hk z hz => by rw [hVs k hk] at hz; exact hz, fun k hk K hKV hKc => ?_, fun k _ w => encard_fibre_on_le _ w,
      fun k hk a => (u2 a k hk).1, fun k hk a z hz => ?_, fun k hk a => (u3 a k hk).1, fun k hk a => (u3 a k hk).2.1, fun k hk a => (u3 a k hk).2.2, fun a b hab => ?_⟩
    · rw [hVs k hk, inter_eq_right.2 (preimage_mono hKV)]; exact isCompact_preimage_fc hKc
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
  have key := H (ZMod p) m V φ (fun _ => fc c) (fun k a => U a k) _ D' (fun k a => C (a + k)) (2 ^ (m / p + 1)) (fun k hk a => (u2 a k hk).2.2.2) (fun k _ a => by have := hCm (a + k); rwa [add_assoc, ← Nat.cast_succ] at this)
    (fun a => hC _) (fun a => hCn _) hdeg W w ε hW hε hε1 (le_trans (by gcongr; linarith) hw) (by rw [hshift]; simpa [hV] using hWc) (fun a => by show cap (C (a + m)) (U a m) < _; rw [u1]; exact hwc _) (by rw [ZMod.card]; simpa [hV] using hsum)
  rw [ZMod.card] at key
  refine key.trans (le_of_eq ?_)
  push_cast
  rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring

end MLC.Covering
