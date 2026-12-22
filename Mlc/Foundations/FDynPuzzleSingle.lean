import Mlc.Foundations.FDynPuzzleNull

/-!
# One genuine ring at a time

The comparison of moduli along a univalent branch (`ringMod_le_of_injOn`) assumed the compact
containment of the outer ring as well as of the inner one. Since the frontiers of the pieces are
null (`volume_frontier_piece`), the area of the outer piece equals the area of its closure, and the
push-forward of a metric needs injectivity on the open piece only. So the univalent step needs only
the genuineness of the ring that is measured.

Consequently a *good* depth is one genuine critical ring, `closure P_{q+1}(0) ⊆ P_q(0)`, equivalently
`z_q` lies in a depth-`1` piece whose closure misses the rays; this is the form of Yoccoz's argument.
-/

open Complex Filter Topology Set MeasureTheory
open scoped ENNReal Real

namespace MLC.Foundations.Qc

open MLC.Research

/-- **Modulus comparison under a map with bounded fibres on an open set whose frontier is null.**
The ring `G` may reach the frontier of `U`: only the fibres in `U` are counted. -/
theorem extLength_joinFamily_image_le_of_closure {U G E F : Set ℂ} {f : ℂ → ℂ} {d : ℕ}
    (hU : IsOpen U) (hf : Differentiable ℂ f) (hGU : G ⊆ closure U)
    (hfr : volume (frontier U) = 0) (hEF : Disjoint (f '' E) (f '' F)) (hd : 0 < d)
    (hcard : ∀ w : ℂ, {z ∈ U | f z = w}.encard ≤ d) :
    extLength volume (joinFamilyMeasures (f '' G) (f '' E) (f '' F)) ≤
      d * extLength volume (joinFamilyMeasures G E F) := by
  have hfm : Measurable f := hf.continuous.measurable
  let Y := joinFamilyMeasures (f '' G) (f '' E) (f '' F)
  let Y' : Set (Measure ℂ) := {ν' | ∃ ν ∈ Y, ν ≤ ν'}
  have harea := MLC.Foundations.Form.areaMultiplicity_of_fibre_bound hU hf.differentiableOn hcard
  have htransport (μ) (hμ : μ ∈ joinFamilyMeasures G E F) :
      (μ.withDensity (fun z => ENNReal.ofReal ‖deriv f z‖)).map f ∈ Y' := by
    obtain ⟨γ, ⟨hγ, hr⟩, rfl⟩ := hμ
    obtain ⟨δ, hδ, hrδ, _, _, _, _, hle⟩ := exists_rectifiable_joinCurve_image isOpen_univ
      hf.differentiableOn hfm (subset_univ _) hEF hγ hr
    exact ⟨curveMeasure δ, ⟨δ, ⟨hδ, hrδ⟩, rfl⟩, hle⟩
  have hrestrict : extLength (volume.restrict U) (joinFamilyMeasures G E F) ≤
      extLength volume (joinFamilyMeasures G E F) := by
    have hae : volume.restrict U = volume.restrict (closure U) := by
      refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
      · rw [sdiff_eq_empty.2 subset_closure, measure_empty]
      · rw [← hU.frontier_eq]; exact hfr
    rw [hae]
    apply extLength_restrict_le isClosed_closure.measurableSet
    rintro _ ⟨γ, ⟨hγ, _⟩, rfl⟩
    rw [curveMeasure, Measure.restrict_apply isClosed_closure.measurableSet.compl,
      Set.disjoint_iff_inter_eq_empty.mp (disjoint_compl_left.mono_right (hγ.2.1.trans hGU)),
      measure_empty]
  calc extLength volume Y ≤ extLength volume Y' := extLength_mono fun _ hμ => hμ
    _ ≤ d * extLength (volume.restrict U) (joinFamilyMeasures G E F) :=
      extLength_pullback_le hfm (measurable_deriv f).norm.ennreal_ofReal
        (by exact_mod_cast hd.ne') (by simp) harea htransport
    _ ≤ _ := by gcongr

end MLC.Foundations.Qc

namespace MLC.Quadratic

noncomputable section

/-- **The pull-back along a univalent branch does not decrease the modulus, from the genuineness of
the image ring only.** Over a ray datum: if `f` is injective on `P_{m+1}(x)` and the ring of depth
`m + 1` around `f x` is genuine, then `ringMod (m+1) (f x) ≤ ringMod (m+2) x`. -/
theorem ringMod_le_of_injOn_single {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ)
    {ρ : ℝ} (hρ : 0 < ρ) {m : ℕ} {x : ℂ} (hx : x ∈ (d.toBase h hρ).domain (m + 3))
    (hinj : Set.InjOn (fc c) ((d.toBase h hρ).piece (m + 1) x))
    (hnestDown : (d.toBase h hρ).NestedAt (m + 1) (fc c x)) :
    (d.toBase h hρ).ringMod (m + 1) (fc c x) ≤ (d.toBase h hρ).ringMod (m + 2) x := by
  set B := d.toBase h hρ with hB
  have hx2 : x ∈ B.domain (m + 2) := B.domain_succ_subset _ hx
  have hx1 : x ∈ B.domain (m + 1) := B.domain_succ_subset _ hx2
  have hmono : B.piece (m + 3) x ⊆ B.piece (m + 1) x :=
    (B.piece_succ_subset hx).trans (B.piece_succ_subset hx2)
  have := MLC.Foundations.Qc.extLength_joinFamily_image_le_of_closure (U := B.piece (m + 1) x)
    (d := 1) (f := fc c) (G := B.ring (m + 2) x) (E := frontier (B.piece (m + 3) x))
    (F := frontier (B.piece (m + 2) x)) (B.isOpen_piece _ _) (differentiable_fc c)
    (fun b hb => closure_mono (B.piece_succ_subset hx2) hb.1)
    (volume_frontier_piece h d hρ _ _) ?_ one_pos ?_
  · have hG : fc c '' B.ring (m + 2) x ⊆ B.ring (m + 1) (fc c x) := by
      rintro _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
      refine ⟨B.closure_image_subset hx2 ⟨b, hb1, rfl⟩, fun hfb => hb2 ?_⟩
      rw [← B.image_piece_succ hx] at hfb
      obtain ⟨b', hb', hbb⟩ := hfb
      have hb'U : b' ∈ B.piece (m + 1) x := hmono hb'
      have hsq : b' = b ∨ b' = -b := by
        have : b' ^ 2 = b ^ 2 := by simpa [fc] using hbb
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
      rcases hsq with rfl | hneg
      · exact hb'
      · exfalso
        have hb0 : b ≠ 0 := by
          rintro rfl
          simp at hneg
          exact hb2 (hneg ▸ hb')
        -- `b = -b'` is a limit of points `u` of `P_{m+1}(x)` with `-u` in `P_{m+1}(x)`
        have hVo : IsOpen ((fun z => -z) ⁻¹' B.piece (m + 1) x ∩ {z | z ≠ 0}) :=
          ((B.isOpen_piece _ _).preimage continuous_neg).inter isOpen_ne
        have hbV : b ∈ (fun z => -z) ⁻¹' B.piece (m + 1) x ∩ {z | z ≠ 0} :=
          ⟨by simpa [hneg] using hb'U, hb0⟩
        have hbcl : b ∈ closure (B.piece (m + 1) x) := closure_mono (B.piece_succ_subset hx2) hb1
        obtain ⟨u, ⟨hu1, hu0⟩, hu⟩ := mem_closure_iff.1 hbcl _ hVo hbV
        have := hinj hu hu1 (by simp [fc])
        exact hu0 (by linear_combination this / 2)
    refine le_trans (MLC.Research.extLength_mono ?_) (by simp at this; exact this)
    rintro μ ⟨γ, ⟨⟨hs, htr, hEγ, hFγ⟩, hr⟩, rfl⟩
    exact ⟨MLC.Foundations.Qc.curveMeasure γ, ⟨γ, ⟨⟨hs, htr.trans hG,
      hEγ.mono (inter_subset_inter_right _ (B.frontier_image_subset hx)),
      hFγ.mono (inter_subset_inter_right _ (B.frontier_image_subset hx2))⟩, hr⟩, rfl⟩, le_rfl⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have h1 := B.frontier_image_subset hx ⟨a, ha, rfl⟩
    have h2 := B.frontier_image_subset hx2 ⟨b, hb, rfl⟩
    rw [hab] at h2
    have := hnestDown (frontier_subset_closure h1)
    rw [(B.isOpen_piece (m + 1) (fc c x)).frontier_eq] at h2
    exact h2.2 this
  · intro w
    rw [Nat.cast_one, Set.encard_le_one_iff]
    rintro a b ⟨ha, rfl⟩ ⟨hb, hab⟩
    exact (hinj hb ha hab).symm

/-- **Transport of the modulus along an orbit, from one genuine ring at the start.** If the ring of
depth `n + N + 1` around `y` is genuine, then
`mod(P_{n+1}(f^N y) ∖ P_{n+2}(f^N y)) ≤ 2^{#C} · mod(P_{n+N+1}(y) ∖ P_{n+N+2}(y))`. -/
theorem puzzle_ring_modulus_orbit_single {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {n N : ℕ} {y : ℂ}
    (hy : y ∈ (d.toBase h hρ).domain (n + N + 2)) {C : Finset ℕ} (hC : C ⊆ Finset.range N)
    (hO : OrbitSteps h d hρ n N y C) (hn1 : (d.toBase h hρ).NestedAt (n + N + 1) y) :
    (d.toBase h hρ).ringMod (n + 1) ((fc c)^[N] y) ≤
      2 ^ C.card * (d.toBase h hρ).ringMod (n + N + 1) y := by
  set B := d.toBase h hρ with hB
  have hy2 : y ∈ B.domain (n + N + 1 + 1) := hy
  set a : ℕ → ℝ≥0∞ := fun j => B.ringMod (n + (N - j) + 1) ((fc c)^[j] y) with ha
  set w : ℕ → ℝ≥0∞ := fun j => if j ∈ C then 2 else 1 with hw
  have hstep : ∀ j < N, a (j + 1) ≤ w j * a j := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, j + k + 1 = N := ⟨N - j - 1, by omega⟩
    have e1 : N - (j + 1) = k := by omega
    have e2 : N - j = k + 1 := by omega
    simp only [ha, hw, e1, e2, Function.iterate_succ_apply' (fc c) j y]
    have hx : (fc c)^[j] y ∈ B.domain (n + k + 1 + 2) :=
      PuzzleBase.iterate_mem_domain (by rwa [show n + k + 1 + 2 + j = n + N + 2 by omega])
    have hdown : B.NestedAt (n + k + 1) (fc c ((fc c)^[j] y)) := by
      have := hn1.iterate hy2 (i := j + 1) (by omega)
      rwa [show n + N + 1 - (j + 1) = n + k + 1 by omega, Function.iterate_succ_apply'] at this
    by_cases hjC : j ∈ C
    · rw [ite_eq_left hjC]
      exact B.ringMod_le_two_mul hx (hO.1 j k hk hjC) hdown
    · rw [ite_eq_right hjC, one_mul]
      have hx' : (fc c)^[j] y ∈ B.domain (n + k + 3) := hx
      have hx1 : (fc c)^[j] y ∈ B.domain (n + k + 1) :=
        B.domain_succ_subset _ (B.domain_succ_subset _ hx')
      exact ringMod_le_of_injOn_single h d hρ hx'
        (puzzle_piece_injOn h hc d hρ (n + k) hx1 (hO.2 j k hk hjC)) hdown
  have hchain := chain_le hstep
  have hprod : ∏ j ∈ Finset.range N, w j = 2 ^ C.card := by
    simp only [hw]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hC]
  rw [hprod] at hchain
  simpa [ha, Nat.add_comm] using hchain

/-- **A strict child has at least half the modulus of its parent, from the genuineness of the child
ring.** -/
theorem puzzle_ring_modulus_strict_child_single {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N) {sd : ℕ → ℕ}
    (hsd : ∀ j, 1 ≤ j → ∀ n, (fc c)^[j] 0 ∈ (d.toBase h hρ).piece n 0 ↔ n < sd j) {p N : ℕ}
    (hp : 1 ≤ p) (hS : Tableau.Strict sd p N) (hn1 : (d.toBase h hρ).NestedAt (p + N) 0) :
    (d.toBase h hρ).ringMod p 0 ≤ 2 * (d.toBase h hρ).ringMod (p + N) 0 := by
  set B := d.toBase h hρ with hB
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  obtain ⟨hN, hNH, hdiag⟩ := hS
  have hret : (fc c)^[N] 0 ∈ B.piece (n + 2) 0 := (hsd N hN (n + 2)).2 (by omega)
  have huni : ∀ i, 0 < i → i < N → (fc c)^[i] 0 ∉ B.piece (n + N - i) 0 := by
    intro i hi0 hiN hmem
    have h1 := (hsd i hi0 _).1 hmem
    have h2 := hdiag i hi0 hiN
    omega
  have h0 : (0 : ℂ) ∈ B.domain (n + N + 2) := hy _
  have hO : OrbitSteps h d hρ n N 0 {0} := by
    refine ⟨fun i k hik hi => ?_, fun i k hik hi => ?_⟩
    · have hi0 : i = 0 := by simpa using hi
      subst hi0
      have hcN : c ∈ B.domain (n + N + 1) := by
        rw [PuzzleBase.domain_succ] at h0
        simpa [fc] using h0
      have hk : n + k + 1 + 1 = n + N + 1 := by omega
      have : fc c ((fc c)^[0] 0) = c := by simp [fc]
      rw [this, hk]
      exact B.mem_piece_self hcN
    · have hi0 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · exact absurd (by simp [h]) hi
        · exact h
      intro hcrit
      have := (B.critical_value_mem_piece_iff).1 hcrit
      rw [show n + k + 1 = n + N - i by omega] at this
      exact huni i hi0 (by omega) this
  have hC : ({0} : Finset ℕ) ⊆ Finset.range N := by
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    simp [hi0]
    omega
  rw [show n + 1 + N = n + N + 1 by omega] at hn1 ⊢
  have horb := puzzle_ring_modulus_orbit_single h hc d hρ h0 hC hO hn1
  have hdomN : (fc c)^[N] 0 ∈ B.domain (n + 2) := B.piece_subset_domain _ _ hret
  have hdom0 : (0 : ℂ) ∈ B.domain (n + 2) := B.mem_domain_of_mem_piece hret
  rw [B.ringMod_congr hdomN hdom0 (B.piece_eq_of_mem hret), Finset.card_singleton, pow_one] at horb
  exact horb

/-- **Divergent moduli over interleaved genuine depths shrink the pieces.** If the rings at the depths
`ℓ j` are genuine, between two consecutive `ℓ j` there is another genuine depth, and the moduli at
the depths `ℓ j` have divergent sum, then every connected subset of `⋂ P_j(y)` has at most one
point. -/
theorem puzzle_shrinks_of_interleaved {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {y : ℂ} (hy : ∀ N, y ∈ (d.toBase h hρ).domain N)
    {ℓ : ℕ → ℕ} (hnest : ∀ j, (d.toBase h hρ).NestedAt (ℓ j) y)
    (hmid : ∀ j, ∃ k, ℓ j < k ∧ k < ℓ (j + 1) ∧ (d.toBase h hρ).NestedAt k y)
    (hdiv : ∑' j, (d.toBase h hρ).ringMod (ℓ j) y = ⊤) {E : Set ℂ} (hE : IsPreconnected E)
    (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j y) : E.Subsingleton := by
  set B := d.toBase h hρ with hB
  set Q : ℕ → Set ℂ := fun k => B.piece (ℓ (k / 2) + k % 2) y with hQ
  have hQe : ∀ j, Q (2 * j) = B.piece (ℓ j) y := fun j => by
    simp only [hQ, show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega, add_zero]
  have hQo : ∀ j, Q (2 * j + 1) = B.piece (ℓ j + 1) y := fun j => by
    simp only [hQ, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]
  have hnestQ : ∀ k, closure (Q (k + 1)) ⊆ Q k := by
    intro k
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [hQo, hQe]
      exact hnest j
    · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, hQe, hQo]
      obtain ⟨k, hk1, hk2, hk⟩ := hmid j
      exact (closure_mono (B.piece_anti (show k + 1 ≤ ℓ (j + 1) by omega) (hy _))).trans
        (hk.trans (B.piece_anti (show ℓ j + 1 ≤ k by omega) (hy _)))
  set F : ℕ → ℝ≥0∞ := fun k => MLC.Research.extLength MeasureTheory.volume
    (MLC.Foundations.Qc.joinFamilyMeasures (closure (Q k) \ Q (k + 1)) (frontier (Q (k + 1)))
      (frontier (Q k))) with hF
  have hFe : ∀ j, F (2 * j) = B.ringMod (ℓ j) y := fun j => by
    simp only [hF, hQe, hQo]
    rfl
  have hFtop : ∑' k, F k = ⊤ := by
    refine top_unique (le_trans (le_of_eq hdiv.symm) ?_)
    calc ∑' j, B.ringMod (ℓ j) y = ∑' j, F (2 * j) := tsum_congr fun j => (hFe j).symm
      _ ≤ ∑' k, F k := tsum_comp_le_tsum_of_injective
          (fun a b hab => by simpa using hab) F
  refine MLC.Foundations.Qc.subsingleton_of_tsum_ring_eq_top (P := Q)
    (fun k => B.isOpen_piece _ _) hnestQ ?_ hFtop hE (fun k => hEP _)
  exact (B.isBounded_closure_piece_zero y).subset
    (closure_mono (B.piece_anti (Nat.zero_le _) (hy _)))

/-- **Divergent moduli of the genuine rings shrink the pieces** (the degenerate rings counted as
`0`). The genuine depths are infinitely many (each genuine ring around a nontrivial continuum has a
finite modulus); along their enumeration, the even or the odd terms carry the divergence, and the
other terms interleave. -/
theorem puzzle_shrinks_of_nested_divergent {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {y : ℂ} (hy : ∀ N, y ∈ (d.toBase h hρ).domain N)
    [DecidablePred fun j => (d.toBase h hρ).NestedAt j y]
    (hdiv : ∑' j, (if (d.toBase h hρ).NestedAt j y then (d.toBase h hρ).ringMod j y else 0) = ⊤)
    {E : Set ℂ} (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j y) :
    E.Subsingleton := by
  set m : ℕ → ℝ≥0∞ := fun j => if (d.toBase h hρ).NestedAt j y then (d.toBase h hρ).ringMod j y
    else 0 with hm
  intro a ha b hb
  by_contra hne
  have hfin : ∀ j, (d.toBase h hρ).NestedAt j y → (d.toBase h hρ).ringMod j y ≠ ⊤ := by
    intro j hj
    have hD : 0 < dist b a := dist_pos.2 (Ne.symm hne)
    obtain ⟨r, hr⟩ := ((d.toBase h hρ).isBounded_closure_piece_zero y).subset_ball a
    have hcl : closure ((d.toBase h hρ).piece j y) ⊆ Metric.ball a (max r (dist b a + 1)) :=
      (closure_mono ((d.toBase h hρ).piece_anti (Nat.zero_le _) (hy _))).trans
        (hr.trans (Metric.ball_subset_ball (le_max_left _ _)))
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (MLC.Foundations.Qc.extLength_join_le_of_continuum ((d.toBase h hρ).isOpen_piece _ _)
        ((d.toBase h hρ).isOpen_piece _ _) hj hcl hE (hEP _) ha hb hD le_rfl
        (lt_max_of_lt_right (by linarith)))
  set D : Set ℕ := {j | (d.toBase h hρ).NestedAt j y} with hD
  have hDinf : D.Infinite := by
    intro hDf
    have : ∑' j, m j ≠ ⊤ := by
      rw [tsum_eq_sum (s := hDf.toFinset) (fun k hk => by
        simp only [Set.Finite.mem_toFinset, hD, Set.mem_ofPred_eq] at hk
        simp only [hm, ite_eq_right hk])]
      refine ENNReal.sum_ne_top.2 fun k hk => ?_
      simp only [Set.Finite.mem_toFinset, hD, Set.mem_ofPred_eq] at hk
      simp only [hm, ite_eq_left hk]
      exact hfin _ hk
    exact this hdiv
  have : Infinite D := hDinf.to_subtype
  set e := Nat.Subtype.orderIsoOfNat D with he
  set r : ℕ → ℝ≥0∞ := fun k => (d.toBase h hρ).ringMod (e k) y with hr
  have hmono : ∀ i j, i < j → (e i : ℕ) < e j := fun i j hij => e.strictMono hij
  have hgood : ∀ k, (d.toBase h hρ).NestedAt (e k) y := fun k => (e k).2
  have hrtop : ∑' k, r k = ⊤ := by
    rw [← hdiv]
    have h1 : ∑' k, r k = ∑' x : D, m x := by
      rw [← e.toEquiv.tsum_eq]
      refine tsum_congr fun k => ?_
      simp only [hm, hr, OrderIso.coe_toEquiv]
      rw [ite_eq_left (hgood k)]
    rw [h1]
    refine tsum_subtype_eq_of_support_subset (f := m) (s := D) fun k hk => ?_
    by_contra hks
    exact hk (by simp only [hm]; exact ite_eq_right hks)
  have hsplit := tsum_even_add_odd (f := r) CompleteLattice.summable CompleteLattice.summable
  rw [hrtop, ENNReal.add_eq_top] at hsplit
  have key : ∀ i : ℕ, ∑' k, r (2 * k + i) = ⊤ → False := by
    intro i hi
    refine hne (puzzle_shrinks_of_interleaved h d hρ hy (ℓ := fun j => e (2 * j + i))
      (fun j => hgood _) (fun j => ⟨e (2 * j + i + 1), hmono _ _ (by omega),
        by have := hmono (2 * j + i + 1) (2 * (j + 1) + i) (by omega); exact this, hgood _⟩)
      hi hE hEP ha hb)
  rcases hsplit with h0 | h1
  · exact key 0 (by simpa using h0)
  · exact key 1 h1

/-- **The pieces around the critical point shrink for a recurrent critical orbit with one genuine
critical ring beyond the critical value** (the hypothesis of Yoccoz's argument). Over a ray datum,
with `0` in every domain, no point `z_j`, `j ≥ 1`, in all the pieces `P_n(0)`, and a recurrent
critical orbit: if `c ∉ P_r(0)` and the closure of the depth-`1` piece around `z_{r+1}` misses the
rays, every connected subset of `⋂ P_n(0)` has at most one point. -/
theorem puzzle_shrinks_of_recurrent_single {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (d.toBase h hρ).piece n 0)
    (hrecur : ∀ n X, ∃ j, X ≤ j ∧ (fc c)^[j] 0 ∈ (d.toBase h hρ).piece n 0)
    {r : ℕ} (hcr : c ∉ (d.toBase h hρ).piece r 0)
    (hΓ : closure ((d.toBase h hρ).piece 1 ((fc c)^[r + 1] 0)) ∩ d.Γ = ∅)
    {E : Set ℂ} (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j 0) :
    E.Subsingleton := by
  classical
  set B := d.toBase h hρ with hB
  obtain ⟨sd, hsd⟩ := exists_semiCritDepth h d hρ hy hfin
  obtain ⟨hT, hA⟩ := tableau_rules_of_puzzle h hc d hρ hsd
  have hrec : ∀ Bd X : ℕ, ∃ j, X ≤ j ∧ Bd ≤ sd j := by
    intro Bd X
    obtain ⟨j, hj, hjm⟩ := hrecur Bd (max X 1)
    refine ⟨j, le_trans (le_max_left _ _) hj, ?_⟩
    have := (hsd j (le_trans (le_max_right _ _) hj) Bd).1 hjm
    omega
  have hdom1 : (fc c)^[r + 1] 0 ∈ B.domain 1 :=
    PuzzleBase.iterate_mem_domain (by simpa using hy (1 + (r + 1)))
  have hroot : B.NestedAt (r + 1) 0 := by
    have h0 := B.nestedAt_of_interior (n := 0) (by simpa using hdom1) (by rw [Function.iterate_zero_apply]; exact hΓ)
    simpa using PuzzleBase.NestedAt.of_iterate (p := 0) (N := r + 1) (hy _) h0
  have hr1 : sd 1 < r + 1 := by
    have := (hsd 1 le_rfl r).not.1 (by simpa [fc] using hcr)
    omega
  have hchild : ∀ p N, 1 ≤ p → B.NestedAt p 0 → Tableau.Strict sd p N → B.NestedAt (p + N) 0 := by
    intro p N _ hn hS
    have hret : (fc c)^[N] 0 ∈ B.piece (p + 1) 0 := (hsd N hS.1 (p + 1)).2 (by have := hS.2.1; omega)
    exact PuzzleBase.NestedAt.of_iterate (hy _) (hn.congr hret (hy _))
  set m : ℕ → ℝ≥0∞ := fun j => if B.NestedAt j 0 then B.ringMod j 0 else 0 with hm
  have hdiv : ∑' j, m j = ⊤ := by
    refine Tableau.tableau_tsum_modulus_top_good hT hA hrec (fun q => B.NestedAt q 0) hchild
      (fun p N hp hG hS => ?_) (fun j hj => ?_) hr1 hroot
    · have hG' : B.NestedAt (p + N) 0 := hchild p N hp hG hS
      simp only [hm, ite_eq_left hG, ite_eq_left hG']
      exact puzzle_ring_modulus_strict_child_single h hc d hρ hy hsd hp hS hG'
    · simp only [hm, ite_eq_left hj]
      exact (B.ringMod_pos hj).ne'
  exact puzzle_shrinks_of_nested_divergent h d hρ hy hdiv hE hEP

/-- **The pieces around a point whose orbit avoids the critical piece shrink when infinitely many
orbit points lie in depth-`1` pieces whose closures miss the rays.** -/
theorem puzzle_shrinks_of_nonrecurrent_single {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    {y : ℂ} (hy : ∀ N, y ∈ (d.toBase h hρ).domain N) {m : ℕ}
    (hnr : ∀ i, c ∉ (d.toBase h hρ).piece m ((fc c)^[i + 1] y))
    (hgood : ∀ X, ∃ j, X ≤ j ∧ closure ((d.toBase h hρ).piece 1 ((fc c)^[j] y)) ∩ d.Γ = ∅)
    {E : Set ℂ} (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j y) :
    E.Subsingleton := by
  classical
  set B := d.toBase h hρ with hB
  have hdom : ∀ a N, (fc c)^[N] y ∈ B.domain a := fun a N =>
    PuzzleBase.iterate_mem_domain (a := a) (i := N) (hy _)
  have hpull : ∀ p N, closure (B.piece 1 ((fc c)^[p + N] y)) ∩ d.Γ = ∅ →
      B.NestedAt p ((fc c)^[N] y) := by
    intro p N hΓ
    have h0 : B.NestedAt 0 ((fc c)^[p] ((fc c)^[N] y)) := by
      rw [← Function.iterate_add_apply]
      exact B.nestedAt_of_interior (n := 0) (hdom _ _) (by rw [Function.iterate_zero_apply]; exact hΓ)
    simpa using PuzzleBase.NestedAt.of_iterate (p := 0) (N := p) (hdom _ _) h0
  set J : Set ℕ := {N | B.NestedAt (m + 1) ((fc c)^[N] y)} with hJ
  have hJinf : J.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun X => ?_
    obtain ⟨j, hj, hΓ⟩ := hgood (X + m + 2)
    refine ⟨j - (m + 1), hpull (m + 1) _ ?_, by omega⟩
    rwa [show m + 1 + (j - (m + 1)) = j by omega]
  obtain ⟨δ, hδ, hδS⟩ := B.exists_uniform_ringMod_pos (n := m + 1)
    (B.finite_pieces_of_zero (puzzle_depth0_finite h d hρ) (m + 2))
    (S := (fun N => (fc c)^[N] y) '' J) (by rintro _ ⟨N, -, rfl⟩; exact hdom _ _)
    (by rintro _ ⟨N, hN, rfl⟩; exact hN)
  have hlow : ∀ N ∈ J, δ ≤ B.ringMod (m + N + 1) y ∧ B.NestedAt (m + N + 1) y := by
    intro N hN
    have hn1 : B.NestedAt (m + N + 1) y := by
      have := PuzzleBase.NestedAt.of_iterate (p := m + 1) (hy _) hN
      rwa [show m + 1 + N = m + N + 1 by omega] at this
    have hO : OrbitSteps h d hρ m N y ∅ := by
      refine ⟨fun i k _ hi => absurd hi (Finset.notMem_empty i), fun i k _ _ hcm => ?_⟩
      have hz : (fc c)^[i + 1] y ∈ B.domain (m + k) := hdom _ _
      exact hnr i (B.piece_add_subset m hz (by rwa [Function.iterate_succ_apply']))
    have horb := puzzle_ring_modulus_orbit_single h hc d hρ (hy _) (Finset.empty_subset _) hO hn1
    rw [Finset.card_empty, pow_zero, one_mul] at horb
    exact ⟨(hδS _ ⟨N, hN, rfl⟩).trans horb, hn1⟩
  set g : ℕ → ℝ≥0∞ := fun j => if B.NestedAt j y then B.ringMod j y else 0 with hg
  have hdiv : ∑' j, g j = ⊤ := by
    have : Infinite J := hJinf.to_subtype
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ∑' _ : J, δ := (ENNReal.tsum_const_eq_top_of_ne_zero hδ.ne').symm
      _ ≤ ∑' x : J, g (m + (x : ℕ) + 1) := tsum_le_tsum fun x => by
          obtain ⟨hδx, hGx⟩ := hlow x x.2
          simp only [hg, ite_eq_left hGx]
          exact hδx
      _ ≤ ∑' j, g j := tsum_comp_le_tsum_of_injective
          (f := fun x : J => m + (x : ℕ) + 1)
          (fun a b hab => Subtype.ext (by simpa using hab)) g
  exact puzzle_shrinks_of_nested_divergent h d hρ hy hdiv hE hEP

/-- **The pieces around the critical point shrink when infinitely many points of the critical
orbit lie in depth-`1` pieces whose closures miss the rays** (recurrent or not). Over a ray datum,
with `0` in every domain and no point `z_j`, `j ≥ 1`, of the critical orbit in all the pieces
`P_n(0)`. The hypothesis says that the critical orbit is not eventually trapped in the depth-`1`
pieces adjacent to `α`; equivalently, infinitely many critical rings are genuine annuli. -/
theorem puzzle_shrinks_of_critical_orbit_single {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (d.toBase h hρ).piece n 0)
    (hgood : ∀ X, ∃ j, X ≤ j ∧ closure ((d.toBase h hρ).piece 1 ((fc c)^[j] 0)) ∩ d.Γ = ∅)
    {E : Set ℂ} (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j 0) :
    E.Subsingleton := by
  set B := d.toBase h hρ with hB
  by_cases hrecur : ∀ n X, ∃ j, X ≤ j ∧ (fc c)^[j] 0 ∈ B.piece n 0
  · obtain ⟨n₁, hn₁⟩ := hfin 1 le_rfl
    obtain ⟨j, hj, hΓ⟩ := hgood (n₁ + 1)
    have hcr : c ∉ B.piece (j - 1) 0 := fun hc' =>
      hn₁ (by simpa [fc] using B.piece_anti (show n₁ ≤ j - 1 by omega) (hy _) hc')
    refine puzzle_shrinks_of_recurrent_single h hc d hρ hy hfin hrecur hcr ?_ hE hEP
    rwa [show j - 1 + 1 = j by omega]
  · push Not at hrecur
    obtain ⟨n, X, hnX⟩ := hrecur
    have hy' : ∀ N, (fc c)^[X] 0 ∈ B.domain N := fun N =>
      PuzzleBase.iterate_mem_domain (a := N) (i := X) (hy _)
    have hnr : ∀ i, c ∉ B.piece n ((fc c)^[i + 1] ((fc c)^[X] 0)) := by
      intro i hci
      have e : (fc c)^[i + 1] ((fc c)^[X] 0) = fc c ((fc c)^[i + X] 0) := by
        rw [← Function.iterate_add_apply, Nat.add_right_comm, Function.iterate_succ_apply']
      rw [e, B.critical_value_mem_piece_iff] at hci
      exact hnX (i + X) (by omega) (B.piece_anti (Nat.le_succ n) (hy _) hci)
    have hgood' : ∀ X', ∃ j, X' ≤ j ∧
        closure (B.piece 1 ((fc c)^[j] ((fc c)^[X] 0))) ∩ d.Γ = ∅ := by
      intro X'
      obtain ⟨j, hj, hΓ⟩ := hgood (X' + X)
      refine ⟨j - X, by omega, ?_⟩
      rwa [← Function.iterate_add_apply, show j - X + X = j by omega]
    have hsub : ((fc c)^[X] '' E).Subsingleton := by
      refine puzzle_shrinks_of_nonrecurrent_single h hc d hρ hy' hnr hgood'
        (hE.image _ (Continuous.continuousOn ((continuous_fc c).iterate X))) fun j => ?_
      rintro _ ⟨x, hx, rfl⟩
      have := B.image_piece_iterate_le (s := j + X) (t := X) (by omega) (x := 0) (hy _)
      rw [Nat.add_sub_cancel] at this
      rw [← this]
      exact ⟨x, hEP _ hx, rfl⟩
    by_cases hne : E.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hfinE : E.Finite := (fc_iterate_preimage_finite c X ((fc c)^[X] x₀)).subset fun x hx =>
        hsub ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩
      exact hfinE.countable.isTotallyDisconnected E subset_rfl hE
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]; exact Set.subsingleton_empty

end

end MLC.Quadratic
