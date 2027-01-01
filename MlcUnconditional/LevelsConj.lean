import MlcUnconditional.LevelStep

/-!
# Levels with one constant give a conjugacy

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "All levels", the parts on the lifts and the conclusion. No code of Kurik, no result of Jaswal.

* **`qcConj_of_levels`**: if there are markings (`LevelOK`) with one bound and one size for arbitrarily large periods, the two polynomials are quasiconformally conjugate.
* **`qcConj_of_tower`**: for this a marking at one level and the data of the renormalizations of the straightened polynomials with uniform bounds are enough.
-/

open Set Filter Topology Complex NoWanderingDomains
open scoped Real

namespace MLC.Qc

open MLC.Quadratic

noncomputable section

/-- **Levels with one constant give a conjugacy.** -/
theorem qcConj_of_levels {x x' : ℂ} (hx : x ∈ MandelbrotSet) (hx' : x' ∈ MandelbrotSet) (hint : interior (K x) = ∅) {t κ κχ : ℝ} (ht : 0 < t) (k0 : 0 ≤ κ) (k1 : κ < 1) (a0 : 0 ≤ κχ) (a1 : κχ < 1)
    (hL : ∀ N : ℕ, ∃ (q : ℕ) (η η' : ℂ) (χ χ' : ℂ → ℂ) (W W' : Set ℂ), N < q ∧ LevelOK x x' q η η' χ χ' W W' t κ ∧ (∀ z ∈ W, QcAt κχ χ z) ∧ ∀ z ∈ W', QcAt κχ χ' z) : QcConj x x' := by
  set c : ℝ := min (t / 4) 1 with hc
  have hc0 : 0 < c := lt_min (by positivity) one_pos
  have hct : 2 * c < t := by have := min_le_left (t / 4) 1; linarith
  obtain ⟨kc, c0, c1, hcap⟩ := exists_caps hc0
  obtain ⟨u10, u11⟩ := compBound_mem a0 a1 c0 c1
  obtain ⟨u20, u21⟩ := compBound_mem u10 u11 a0 a1
  obtain ⟨w0, w1⟩ := transBound_mem u20 u21
  set A := transBound (compBound (compBound κχ kc) κχ) with hA
  have m0 : 0 ≤ max κ A := le_max_of_le_left k0
  have m1 : max κ A < 1 := max_lt k1 w1
  refine qcConj_of_lifts hx hint (differentiableOn_bconj hx hx') (fun z hz => bconj_fc hx hx' hz) (Q := (1 + max κ A) / (1 - max κ A)) fun N => ?_
  obtain ⟨q, η, η', χ, χ', W, W', hNq, ⟨F, F', χi, χi', T, Th, S, FW, FW', X, X', M, Tfar, TD, Tq⟩, qχ, qχ'⟩ := hL N
  have hη := X.mem
  have hη' := X'.mem
  have hp := F.two_le
  obtain ⟨h, h1, h2, h3⟩ := hcap η hη η' hη'
  obtain ⟨β, β1, β2⟩ := normInf_of_diffeo h1 c0
  have gh := geometric_of_normInf c0 c1 β1 β2
  have hh := h1.homeo
  have hi := hh.injective
  have JD : {z ∈ F.D 0 | χ z ∈ K η} ⊆ F.D 0 := fun _ h => h.1
  have JD' : {z ∈ F'.D 0 | χ' z ∈ K η'} ⊆ F'.D 0 := fun _ h => h.1
  have hG0 : ∀ {η w : ℂ}, w ∈ K η → green_function η w = 0 := fun {η w} h => (green_function_eq_zero_iff_mem_K η w).2 h
  have hV : ∀ w, green_function η w < t → green_function η' (h w) < t := fun w hw => cap_level hη hη' hi hc0 (by linarith) h2 hw
  -- the inverse of the cap
  set hv : ℂ → ℂ := ⇑(hh.homeomorph h).symm with hhv
  have e1 : ∀ z, hv (h z) = z := fun z => (hh.homeomorph h).symm_apply_apply z
  have e2 : ∀ z, h (hv z) = z := fun z => (hh.homeomorph h).apply_symm_apply z
  have hB' : ∀ z, c ≤ green_function η' z → hv z = bconj η' η z := fun z hz => by
    have h4 : z ∉ K η' := fun e => by rw [hG0 e] at hz; linarith
    refine hi ?_
    rw [e2, h2 _ (by rw [green_bconj hη' hη h4]; exact hz), bconj_bconj hη' hη h4, bconj_self hη' h4]
  have hV' : ∀ w, green_function η' w < t → green_function η (hv w) < t := fun w hw => cap_level hη' hη (hh.homeomorph h).symm.injective hc0 (by linarith) hB' hw
  -- the map of the plane
  set ψ : ℂ → ℂ := fun z => χi' (h (χ z)) with hψ
  set ψi : ℂ → ℂ := fun z => χi (hv (χ' z)) with hψi
  set R : ℂ → ℂ := F.subst F' T ψ with hR
  set Ri : ℂ → ℂ := F'.subst F S ψi with hRi
  have mψ : ∀ z ∈ F.D 0, ψ z ∈ F'.D 0 ∧ χ' (ψ z) = h (χ z) := fun z hz => ⟨X'.imaps (hV _ (X.maps hz)), X'.right _ (hV _ (X.maps hz))⟩
  have mψi : ∀ z ∈ F'.D 0, ψi z ∈ F.D 0 ∧ χ (ψi z) = hv (χ' z) := fun z hz => ⟨X.imaps (hV' _ (X'.maps hz)), X.right _ (hV' _ (X'.maps hz))⟩
  have i1 : ∀ z ∈ F.D 0, ψi (ψ z) = z := fun z hz => by show χi (hv (χ' (ψ z))) = z; rw [(mψ z hz).2, e1, X.left z hz]
  have i2 : ∀ z ∈ F'.D 0, ψ (ψi z) = z := fun z hz => by show χi' (h (χ (ψi z))) = z; rw [(mψi z hz).2, e2, X'.left z hz]
  have offJ : ∀ {z}, (∀ j < q, z ∉ F.D j) → z ∉ F.all {z ∈ F.D 0 | χ z ∈ K η} := fun {z} hz e => by obtain ⟨j, hj, e⟩ := F.mem_all.1 e; exact hz j hj e.1
  have offJ' : ∀ {z}, (∀ j < q, z ∉ F'.D j) → z ∉ F'.all {z ∈ F'.D 0 | χ' z ∈ K η'} := fun {z} hz e => by obtain ⟨j, hj, e⟩ := F'.mem_all.1 e; exact hz j hj e.1
  have T_off : ∀ {z}, (∀ j < q, z ∉ F.D j) → ∀ j < q, T z ∉ F'.D j := fun {z} hz j hj e => by
    have h4 := M.S_D j hj _ e (M.inv.maps (offJ hz)); rw [M.ST z (offJ hz)] at h4; exact hz j hj h4
  have S_off : ∀ {z}, (∀ j < q, z ∉ F'.D j) → ∀ j < q, S z ∉ F.D j := fun {z} hz j hj e => by
    have h4 := M.D_maps j hj _ e (M.S_maps (offJ' hz)); rw [M.TS z (offJ' hz)] at h4; exact hz j hj h4
  have left : ∀ z, Ri (R z) = z := fun z => by
    by_cases h' : ∃ j < q, z ∈ F.D j
    · obtain ⟨j, hj, h'⟩ := h'
      have h4 := F.iter_map hj h'
      rw [hR, subst_on hj h', hRi, subst_on hj (F'.g_map j hj (mψ _ h4).1), F'.iter_g j hj _ (mψ _ h4).1, i1 _ h4, F.g_iter j hj z h']
    · push Not at h'; rw [hR, subst_off h', hRi, subst_off (T_off h'), M.ST z (offJ h')]
  have right : ∀ z, R (Ri z) = z := fun z => by
    by_cases h' : ∃ j < q, z ∈ F'.D j
    · obtain ⟨j, hj, h'⟩ := h'
      have h4 := F'.iter_map hj h'
      rw [hRi, subst_on hj h', hR, subst_on hj (F.g_map j hj (mψi _ h4).1), F.iter_g j hj _ (mψi _ h4).1, i2 _ h4, F'.g_iter j hj z h']
    · push Not at h'; rw [hRi, subst_off h', hR, subst_off (S_off h'), M.TS z (offJ' h')]
  -- the dilatation
  have Rq : ∀ z, QcAt (max κ A) R z := fun z => by
    by_cases h' : ∃ j < q, z ∈ F.D j
    · obtain ⟨j, hj, h'⟩ := h'
      have h4 := F.iter_map hj h'
      have p1 := QcAt.comp (S := h) (T := χ) (z := (fc x)^[j] z) a0 a1 c0 c1 (qcAt_of_qc c0 β1 β2 _) (qχ _ (FW h4))
      have p2 := QcAt.comp (S := χi') (T := h ∘ χ) (z := (fc x)^[j] z) u10 u11 a0 a1 (X'.qcAt_inv (fun w hw => qχ' w (FW' hw)) (hV _ (X.maps h4))) p1
      exact (qcAt_subst (F' := F') (T := T) u20 u21 hj h' p2 (mψ _ h4).1).mono (le_max_right _ _)
    · push Not at h'
      have h4 : z ∉ F.all {z ∈ F.D 0 | green_function η (χ z) ≤ c} := fun e => by obtain ⟨j, hj, e⟩ := F.mem_all.1 e; exact h' j hj e.1
      refine ((Tq z (offJ h')).congr ?_).mono (le_max_left _ _)
      filter_upwards [(F.isClosed_all (X.compact_level (by linarith)) fun _ h => h.1).isOpen_compl.mem_nhds h4] with w hw
      by_cases hwD : ∃ j < q, w ∈ F.D j
      · obtain ⟨j, hj, hwD⟩ := hwD
        have h5 := F.iter_map hj hwD
        have h6 : c < green_function η (χ ((fc x)^[j] w)) := not_le.1 fun e => hw (F.mem_all.2 ⟨j, hj, hwD, h5, e⟩)
        have h7 : χ ((fc x)^[j] w) ∉ K η := fun e => by rw [hG0 e] at h6; linarith
        have h8 : w ∉ F.all {z ∈ F.D 0 | χ z ∈ K η} := fun e => h7 ((F.mem_all_iff JD hj hwD).1 e).2
        rw [hR, subst_on hj hwD]
        show F'.g j (χi' (h (χ ((fc x)^[j] w)))) = T w
        rw [h2 _ h6.le, ← TD _ h5 h7, ← M.iter_conj hj hwD h8, F'.g_iter j hj _ (M.D_maps j hj w hwD h8)]
      · push Not at hwD; exact subst_off hwD
  have Rc : Continuous R := continuous_iff_continuousAt.2 fun z => (Rq z).continuousAt
  have Rh : IsHomeomorph R := by
    have hc' : ContinuousOn Ri univ := continuousOn_inverse isOpen_univ Rc.continuousOn (mapsTo_univ _ _) (mapsTo_univ _ _) (fun z _ => left z) fun z _ => right z
    exact (Homeomorph.mk ⟨R, Ri, left, right⟩ Rc (continuousOn_univ.1 hc')).isHomeomorph
  have hQ := geometric_of_qcAt Rh m0 m1 Rq
  obtain ⟨H, H0, H1⟩ := M.exists_lifts hx hx' hint hc0 (min_le_right _ _) hct X X' rfl rfl Tfar (fun z hz hzJ => TD z hz fun e => hzJ ⟨hz, e⟩) gh h2 h3 hQ
  refine ⟨H, by rw [H0]; exact hQ, fun z hz => ?_, fun i hi => H1 i (by omega)⟩
  rw [H0, ← Tfar z hz]
  exact subst_off fun j hj e => disjoint_left.1 (M.far_disj j hj) hz e

/-- **A tower of renormalizations with uniform bounds gives a conjugacy.** The size `2 ρ₀ / 2 ^ j` of the discs is the same at all levels; `cS` and `τ` are the numbers for the markings of one level. -/
theorem qcConj_of_tower {k s c₀ : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hc₀ : 0 < c₀) (hcs₀ : 4 * c₀ ≤ s) : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (j : ℕ) {τ cS κχ κ₃ κ : ℝ} (_ : 0 ≤ κχ) (_ : κχ < 1) (_ : 0 ≤ κ₃) (_ : κ₃ < 1) (_ : 0 ≤ κ) (_ : κ < 1) (_ : 2 * (c₀ / 2 ^ j) < τ) (_ : 0 < cS) (_ : cS < ρ₀ / 2 ^ j)
    {x x' : ℂ} (_ : x ∈ MandelbrotSet) (_ : x' ∈ MandelbrotSet) (_ : interior (K x) = ∅) {q m : ℕ → ℕ} {η η' θ θ' : ℕ → ℂ} {χ χ' ω ω' Ψ Ψ' : ℕ → ℂ → ℂ} {W W' Y Y' : ℕ → Set ℂ} (_ : ∀ n, q (n + 1) = q n * m n) (_ : ∀ n, 2 ≤ m n)
    (_ : LevelOK x x' (q 0) (η 0) (η' 0) (χ 0) (χ' 0) (W 0) (W' 0) (2 * (ρ₀ / 2 ^ j)) κ) (_ : ∀ n, OneOK (η n) (η' n) (m n) (θ n) (θ' n) (ω n) (ω' n) (Y n) (Y' n) cS τ κ₃) (_ : ∀ n, Coord k s (θ n) (η (n + 1)) (Ψ n)) (_ : ∀ n, Coord k s (θ' n) (η' (n + 1)) (Ψ' n))
    (_ : ∀ n, ∀ z ∈ W n, χ n z ∈ Y n → green_function (θ n) (ω n (χ n z)) < τ → z ∈ W (n + 1) ∧ χ (n + 1) z = Ψ n (ω n (χ n z))) (_ : ∀ n, ∀ z ∈ W' n, χ' n z ∈ Y' n → green_function (θ' n) (ω' n (χ' n z)) < τ → z ∈ W' (n + 1) ∧ χ' (n + 1) z = Ψ' n (ω' n (χ' n z)))
    (_ : ∀ n, ∀ z ∈ W n, QcAt κχ (χ n) z) (_ : ∀ n, ∀ z ∈ W' n, QcAt κχ (χ' n) z) (_ : ∀ n, ∀ w ∈ Y n, QcAt κχ (ω n) w) (_ : ∀ n, ∀ w ∈ Y' n, QcAt κχ (ω' n) w), QcConj x x' := by
  obtain ⟨ρ₀, hρ₀, hstep⟩ := exists_level_step hk0 hk1 hc₀ hcs₀
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro j τ cS κχ κ₃ κ a0 a1 b0 b1 k0 k1 hτ hcS hcSt x x' hx hx' hint q m η η' θ θ' χ χ' ω ω' Ψ Ψ' W W' Y Y' hq hm L0 O C C' link link' qχ qχ' qω qω'
  obtain ⟨κ₅, c0, c1, hstep⟩ := hstep κχ κ₃ a0 a1 b0 b1
  have key : ∀ n, LevelOK x x' (q n) (η n) (η' n) (χ n) (χ' n) (W n) (W' n) (2 * (ρ₀ / 2 ^ j)) (max κ κ₅) := fun n => by
    induction n with
    | zero =>
      obtain ⟨F, F', χi, χi', T, Th, S, h1, h2, h3, h4, h5, h6, h7, h8⟩ := L0
      exact ⟨F, F', χi, χi', T, Th, S, h1, h2, h3, h4, h5, h6, h7, fun z hz => (h8 z hz).mono (le_max_left _ _)⟩
    | succ n ih =>
      have h1 := hstep j hτ hcS (by linarith) ih (O n) (C n) (C' n) (link n) (link' n) (qχ n) (qχ' n) (qω n) (qω' n)
      rwa [max_assoc, max_self, ← hq n] at h1
  have hgrow : ∀ n, n < q n := fun n => by
    induction n with
    | zero => obtain ⟨F, -⟩ := L0; exact F.pos
    | succ n ih => rw [hq]; have := hm n; nlinarith
  exact qcConj_of_levels hx hx' hint (by positivity) (le_max_of_le_left k0) (max_lt k1 c1) a0 a1 fun N => ⟨q N, η N, η' N, χ N, χ' N, W N, W' N, hgrow N, key N, qχ N, qχ' N⟩

end

end MLC.Qc
