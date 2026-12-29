import MlcUnconditional.TowerCovers

/-!
# The stable system of a primitive level, with a ray at every bush

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

* `WideAt`, `IsWideSystem`: the system of the wide classes at a time `t`, for a quadratic-like map in the form of a fold.
* `Nest.exists_outer`: the covering with infinity over the outer hole.
* `Nest.exists_stable_time`: a time at which every wide class contains a simple arc whose pieces are trivial or have wide images.
* **`Nest.exists_stable_rays`**: at such a time the wide classes form a finite invariant system, and every bush has a ray to infinity that does not meet it.
-/

open Set Filter Topology Metric Complex
open scoped ENNReal

namespace MLC.Waves

open MLC.Quadratic MLC.Tiles

noncomputable section

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ} {D Γ : Set ℂ} {k : ℕ} {K : Fin k → Set ℂ} {next : Fin k → Fin k}

/-- The path `δ` from `K i` to `K j` is in a class that is wide at the time `t`, for the threshold `M`. -/
def WideAt (ω : ℂ ≃ₜ ℂ) (c : ℂ) (D : Set ℂ) (K : Fin k → Set ℂ) (t : ℕ) (M : ℝ≥0∞) (q : Fin k × Fin k × (ℝ → ℂ)) : Prop :=
  IsPath (tsurf ω c D K t) (K q.1) (K q.2.1) q.2.2 ∧ (q.1 = q.2.1 → ¬ Trivial (tsurf ω c D K t) (K q.1) q.2.2) ∧ M < pathWidth (tsurf ω c D K t) (K q.1) (K q.2.1) q.2.2

/-- **The system of the wide classes at the time `t`**: disjoint perpendiculars, one for each class `q a` that is wide for the threshold `M`. The system is invariant. -/
structure IsWideSystem (ω : ℂ ≃ₜ ℂ) (c : ℂ) (D Γ : Set ℂ) (K : Fin k → Set ℂ) (P₀ : ℂ → ℂ) (Pa : Fin k → ℂ → ℂ) (t : ℕ) (M : ℝ≥0∞) {n : ℕ} (q : Fin n → Fin k × Fin k × (ℝ → ℂ)) (L N : Fin n → Seg) (xs ys : Fin n → ℝ) : Prop where
  card : n ≤ 27 * k
  wide : ∀ a, WideAt ω c D K t M (q a)
  arcs : ArcSystem (P₀ ∘ uncayley) K L N xs ys (fun a => (q a).1) (fun a => (q a).2.1)
  marks : ∀ a, L a ∈ marks (P₀ ∘ uncayley) (range (Fin.cons Γ K : Fin (k + 1) → Set ℂ)) ∧ N a ∈ marks (P₀ ∘ uncayley) (range (Fin.cons Γ K : Fin (k + 1) → Set ℂ))
  first : ∀ a, InMark P₀ (Pa (q a).1) (xs a)
  second : ∀ a, InMark P₀ (Pa (q a).2.1) (ys a)
  same : ∀ a, SameLifts P₀ (Pa (q a).1) (Pa (q a).2.1) (arcPath P₀ xs ys a) (q a).2.2
  distinct : ∀ a b, a ≠ b → ((q a).1 = (q b).1 → (q a).2.1 = (q b).2.1 → ¬ SameLifts P₀ (Pa (q b).1) (Pa (q b).2.1) (q a).2.2 (q b).2.2) ∧ ((q a).1 = (q b).2.1 → (q a).2.1 = (q b).1 → ¬ SameLifts P₀ (Pa (q b).2.1) (Pa (q b).1) (q a).2.2 (rev (q b).2.2))
  all : ∀ i j δ, WideAt ω c D K t M (i, j, δ) → ∃ a, SysClass P₀ Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) a i j δ
  inv : InvariantSystem ω c (tsurf ω c D K 0) P₀ K Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1)

namespace Nest

variable (N : Nest ω c D Γ K next)
include N

/-- **The covering with infinity over the outer hole.** -/
theorem exists_outer {Pa : Fin k → ℂ → ℂ} (hR : ∀ i, RingCov (tsurf ω c D K 0) (K i) (Pa i)) : ∃ (P₁ P₀ : ℂ → ℂ) (l : Fin (k + 1) → ℝ), HoleSystem (tsurf ω c D K 0) (Fin.cons Γ K : Fin (k + 1) → Set ℂ) (Fin.cons P₁ Pa) l 0 P₀ := by
  have h3 := N.three
  obtain ⟨z₀, Pa', H⟩ := N.exists_holed 0
  obtain ⟨P₁, hP₁⟩ := N.outR
  have hcov : ∀ i : Fin (k + 1), RingCov (tsurf ω c D K 0) ((Fin.cons Γ K : Fin (k + 1) → Set ℂ) i) ((Fin.cons P₁ Pa : Fin (k + 1) → ℂ → ℂ) i) := Fin.cases hP₁ hR
  choose l hl using fun i => (hcov i).ring
  have hd0 : ∀ i, Disjoint Γ (K i) := fun i => N.outD.mono_right (N.inD i)
  have hdisj : ∀ i j : Fin (k + 1), i ≠ j → Disjoint ((Fin.cons Γ K : Fin (k + 1) → Set ℂ) i) ((Fin.cons Γ K : Fin (k + 1) → Set ℂ) j) := by
    refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ => hd0 j) fun i => Fin.cases (fun _ => (hd0 i).symm) fun j h => N.cyc.disj i j fun e => h (e ▸ rfl)
  have hoff : ∀ i : Fin (k + 1), Disjoint ((Fin.cons Γ K : Fin (k + 1) → Set ℂ) i) (tsurf ω c D K 0) := Fin.cases (N.outD.mono_right fun z hz => hz.1) H.off
  obtain ⟨P₀, h⟩ := exists_holeSystem (K := (Fin.cons Γ K : Fin (k + 1) → Set ℂ)) (P := Fin.cons P₁ Pa) H.isOpen H.connY (Fin.cases N.outC N.cyc.compact) (Fin.cases N.outN N.cyc.nonempty) hoff hdisj (fun i => (hcov i).cov) hl 0
    ⟨(⟨0, by omega⟩ : Fin k).succ, (⟨1, by omega⟩ : Fin k).succ, Fin.succ_ne_zero _, Fin.succ_ne_zero _, fun e => by have := Fin.succ_injective _ e; simp at this⟩
  exact ⟨P₁, P₀, l, h⟩

/-- **The stable system of a primitive level, with a ray at every bush.** -/
theorem exists_stable_rays :
    ∃ (P₀ P₁ : ℂ → ℂ) (Pa : Fin k → ℂ → ℂ) (l : Fin (k + 1) → ℝ), HoleSystem (tsurf ω c D K 0) (Fin.cons Γ K : Fin (k + 1) → Set ℂ) (Fin.cons P₁ Pa) l 0 P₀ ∧ (∀ i, RingCov (tsurf ω c D K 0) (K i) (Pa i)) ∧
      ∀ M : ℕ → ℝ≥0∞, (27 * k + 1 : ℕ) * ENNReal.ofReal (81 * Real.pi) + ENNReal.ofReal classError ≤ M 0 → (∀ t, (54 * k : ℕ) * (M t + ENNReal.ofReal (81 * Real.pi)) + ENNReal.ofReal classError ≤ M (t + 1)) → Monotone M →
        ∃ t ≤ 27 * k, ∃ (n : ℕ) (q : Fin n → Fin k × Fin k × (ℝ → ℂ)) (L N : Fin n → Seg) (xs ys : Fin n → ℝ), IsWideSystem ω c D Γ K P₀ Pa t (M t) q L N xs ys ∧
          ∀ i, ∃ R, RayTo (K i) (outer (sysSet (P₀ ∘ uncayley) K xs ys)) R := by
  classical
  have hinv : MapsTo (fold ω c) (⋃ i, K i) (⋃ i, K i) := N.cyc.mapsTo
  have hlev := N.exists_level 1
  rw [Function.iterate_one, pow_one] at hlev
  obtain ⟨k', I, b, hk, hk', hI, hId, hfib, hpre, hescI, hL⟩ := hlev
  choose z₀ PaT HT using N.exists_holed
  choose P hP using N.exists_dom
  choose P' Pa' L' using fun t => hL t (P t) (hP t)
  have hY1 : ∀ t, (fold ω c)^[1] ⁻¹' tsurf ω c D K t = fold ω c ⁻¹' tsurf ω c D K t := fun t => by rw [Function.iterate_one]
  choose E' z' HI using fun t => (L' t).holed
  have hIU : ∀ z, fold ω c z ∈ ⋃ i, K i ↔ z ∈ ⋃ a, I a := fun z => by
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨a, -, ha⟩ := hfib i z hi
      exact mem_iUnion.2 ⟨a, ha⟩
    · intro h
      obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨b a, (hI a).2.2.2.2 ha⟩
  have hKI : ∀ i, K i ⊆ ⋃ a, I a := fun i z hz => (hIU z).1 (hinv (mem_iUnion.2 ⟨i, hz⟩))
  have H := HT 0
  have hR : ∀ i, RingCov (tsurf ω c D K 0) (K i) (PaT 0 i) := H.ringCov
  obtain ⟨P₁, P₀, l, S⟩ := N.exists_outer hR
  have hP₀ : Dom (tsurf ω c D K 0) P₀ := S.dom
  -- the first level for the marked covering
  obtain ⟨Q', Qa', LQ⟩ := hL 0 P₀ hP₀
  obtain ⟨E₁, z₁, H'⟩ := LQ.holed
  have hP' := LQ.dom
  have he : ∀ z ∈ ball (0 : ℂ) 1, fold ω c (Q' z) = P₀ z := LQ.eq
  rw [hY1, hpre 0] at H' hP'
  set Pa := PaT 0 with hPa
  refine ⟨P₀, P₁, Pa, l, S, hR, fun M hM0 hM hMm => ?_⟩
  -- a stable time
  obtain ⟨t, ht, hst⟩ : ∃ t ≤ 27 * k, ∀ (i j : Fin k) (δ : ℝ → ℂ), IsPath (tsurf ω c D K t) (K i) (K j) δ → (i = j → ¬ Trivial (tsurf ω c D K t) (K i) δ) → M t < pathWidth (tsurf ω c D K t) (K i) (K j) δ →
      ∃ γ, Bridge (tsurf ω c D K (t + 1)) (K i) (K j) γ ∧ SameLifts (P 0) (Pa i) (Pa j) γ δ ∧ IsArc (γ '' Icc 0 1) ∧ ∀ (s u : ℝ) (a a' : Fin k'), 0 ≤ s → s < u → u ≤ 1 → γ s ∈ I a → γ u ∈ I a' → MapsTo γ (Ioo s u) (fold ω c ⁻¹' tsurf ω c D K t) →
        (a = a' ∧ Trivial (fold ω c ⁻¹' tsurf ω c D K t) (I a) (piece γ s u)) ∨
          (IsPath (tsurf ω c D K t) (K (b a)) (K (b a')) (fold ω c ∘ piece γ s u) ∧ (b a = b a' → ¬ Trivial (tsurf ω c D K t) (K (b a)) (fold ω c ∘ piece γ s u)) ∧ M t < pathWidth (tsurf ω c D K t) (K (b a)) (K (b a')) (fold ω c ∘ piece γ s u)) := by
    have hM' : ∀ t, (27 * k' : ℕ) * (M t + ENNReal.ofReal (81 * Real.pi)) + ENNReal.ofReal classError ≤ M (t + 1) := fun t => by
      refine le_trans ?_ (hM t)
      have h : ((27 * k' : ℕ) : ℝ≥0∞) ≤ (54 * k : ℕ) := Nat.cast_le.2 (by omega)
      gcongr ?_ * _ + _
    have hmain := exists_stable_system (f := (fold ω c)^[1]) HT hP HI (fun t => (L' t).dom) (fun s t h => N.surf_anti h) (fun s t _ => N.escapes s t) (fun s t _ i => by
      obtain ⟨ε, hε, h1⟩ := N.far t i
      exact ⟨ε, hε, fun y hy hlt => ⟨h1 y hlt, hy.2⟩⟩) (continuous_fold.iterate 1) (fun t => (L' t).eq) (fun a => (hI a).2.2.2.2) hfib hM0 hM' hMm
    simp only [Function.iterate_one] at hmain
    exact hmain
  -- the smaller surfaces
  have hsub : tsurf ω c D K t ⊆ tsurf ω c D K 0 := N.surf_anti (Nat.zero_le t)
  have hesc : Escapes (tsurf ω c D K 0) (tsurf ω c D K t) := N.escapes 0 t
  have hpathup : ∀ {i j : Fin k} {δ : ℝ → ℂ}, IsPath (tsurf ω c D K t) (K i) (K j) δ → IsPath (tsurf ω c D K 0) (K i) (K j) δ := fun {i j δ} h => ⟨h.cont, h.maps.mono_right hsub, h.first, h.last⟩
  -- the wide classes at the time `t` are wide in the first surface
  have hD : ∀ q ∈ {q | WideAt ω c D K t (M t) q}, IsPath (tsurf ω c D K 0) (K q.1) (K q.2.1) q.2.2 ∧ (q.1 = q.2.1 → ¬ Trivial (tsurf ω c D K 0) (K q.1) q.2.2) ∧ (27 * k + 1 : ℕ) * ENNReal.ofReal (81 * Real.pi) + ENNReal.ofReal classError < pathWidth (tsurf ω c D K 0) (K q.1) (K q.2.1) q.2.2 := by
    rintro ⟨i, j, δ⟩ ⟨h1, h2, h4⟩
    refine ⟨hpathup h1, fun e h => ?_, hM0.trans_lt ((hMm (Nat.zero_le t)).trans_lt (h4.trans_le (pathWidth_le_of_subdomain hP₀ hsub hesc (hR _) (hR _))))⟩
    have e' : i = j := e
    subst e'
    obtain ⟨ε, hε, h5⟩ := N.far t i
    exact h2 rfl (h.of_larger hP₀ (hP t) hsub hesc (hR i) ((HT t).ringCov i) hε (fun y hy hlt => ⟨h5 y hlt, hy.2⟩) h1)
  obtain ⟨n, q, L, N', xs, ys, hcard, hq, hsys, hmarks, hx, hy, hsame, hdist, hall⟩ := exists_wide_system H S hD
  -- the classes do not depend on the covering
  have hch : ∀ {i j : Fin k} {δ₁ δ₂ : ℝ → ℂ}, IsPath (tsurf ω c D K 0) (K i) (K j) δ₁ → IsPath (tsurf ω c D K 0) (K i) (K j) δ₂ → SameLifts (P 0) (Pa i) (Pa j) δ₁ δ₂ → SameLifts P₀ (Pa i) (Pa j) δ₁ δ₂ := fun {i j δ₁ δ₂} g1 g2 => by
    obtain ⟨l₁, r1⟩ := (hR i).ring
    obtain ⟨l₂, r2⟩ := (hR j).ring
    exact (sameLifts_iff hP₀.cov (hP 0).cov hP₀.isOpen hP₀.isOpen hP₀.conn hP₀.conn Subset.rfl escapes_self (hR i).cov (hR j).cov (hR i).cov (hR j).cov r1 r2 r1 r2 one_pos (fun y hy _ => hy) g1.maps g2.maps).1
  -- the system is invariant
  have hinvar : ∀ u, Invariant (fold ω c) P₀ (tsurf ω c D K 0) (foldDisc ω c D (0 + 1) \ ⋃ a, I a) K I Pa b xs ys (fun a => (q a).1) (fun a => (q a).2.1) u := by
    intro u a _ _
    obtain ⟨h1, h2, h4⟩ := hq a
    obtain ⟨γ, g1, g2, -, g4⟩ := hst (q a).1 (q a).2.1 (q a).2.2 h1 h2 h4
    have hγ1 : Bridge (tsurf ω c D K 0) (K (q a).1) (K (q a).2.1) γ := ⟨g1.cont, g1.first, g1.last, fun x hx => N.surf_anti (Nat.zero_le _) (g1.maps hx), g1.inj⟩
    refine ⟨γ, hγ1, (hch hγ1.isPath (hpathup h1) g2).trans hP₀.cov (hR _) (hR _) (hsame a).symm, fun x hx hxI => ⟨N.tower.disc_anti (by omega) (g1.maps hx).1, hxI⟩, fun s v d d' h0 hsv hv1 hs hv hmap => ?_⟩
    have hmap2 : MapsTo γ (Ioo s v) (foldDisc ω c D (t + 1) \ ⋃ a, I a) := fun x hx => ⟨(g1.maps ⟨h0.trans_lt hx.1, hx.2.trans_le hv1⟩).1, (hmap hx).2⟩
    have hmap' : MapsTo γ (Ioo s v) (fold ω c ⁻¹' tsurf ω c D K t) := by rw [hpre t]; exact hmap2
    rcases g4 s v d d' h0 hsv hv1 hs hv hmap' with ⟨e1, htr⟩ | ⟨w1, w2, w3⟩
    · left
      refine ⟨e1, ?_⟩
      subst e1
      change Trivial (fold ω c ⁻¹' tsurf ω c D K t) (I d) (piece γ s v) at htr
      rw [hpre t] at htr
      exact htr.of_subdomain hP' (sdiff_subset_sdiff_left (N.tower.disc_anti (by omega))) (hescI _ _) (H'.ringCov d) (hγ1.piece h0 hsv hv1 hs hv hmap).isPath
    · right
      obtain ⟨a', h5 | h5⟩ := hall (b d) (b d') (fold ω c ∘ piece γ s v) ⟨w1, w2, w3⟩
      · exact ⟨a', .inl h5⟩
      · exact ⟨a', .inr h5⟩
  -- the same without the islands
  have hInv : InvariantSystem ω c (tsurf ω c D K 0) P₀ K Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) := by
    intro a
    obtain ⟨u, hu1, hu2⟩ := H.exists_third (q a).1 (q a).2.1
    obtain ⟨γ, g1, g2, g3, g4⟩ := hinvar _ a hu1 hu2
    refine ⟨γ, g1, g2, fun x hx h1 => ?_, fun s v i j h0 hsv hv1 hs hv hm => ?_⟩
    · have h2 := g3 x hx fun h2 => h1 ((hIU _).2 h2)
      rw [← hpre 0] at h2; exact h2
    · obtain ⟨d, rfl, hsd⟩ := hfib i _ hs
      obtain ⟨d', rfl, hvd⟩ := hfib j _ hv
      have hm' : MapsTo γ (Ioo s v) (foldDisc ω c D (0 + 1) \ ⋃ a, I a) := fun x hx => by rw [← hpre 0]; exact hm hx
      rcases g4 s v d d' h0 hsv hv1 hsd hvd hm' with ⟨e, htr⟩ | h
      · subst e
        exact .inl ⟨rfl, Trivial.image hP₀ continuous_fold he hP' (H'.compact d) (H'.nonempty d) (hI d).2.2.2.2 (hR _) (H'.ringCov d) (g1.piece h0 hsv hv1 hsd hvd hm').isPath htr⟩
      · exact .inr h
  -- the bushes are islands
  have hisl : ∀ i, ∃ d, I d = K i := by
    intro i
    obtain ⟨z, hz⟩ := (N.cyc.nontrivial i).nonempty
    have hfz : fold ω c z ∈ K (next i) := N.cyc.image i ▸ mem_image_of_mem _ hz
    obtain ⟨d, hd, hzd⟩ := hfib (next i) z hfz
    have hsubI : K i ⊆ I d := subset_one (fun a => (hI a).1.isClosed) hId (N.cyc.conn i) (hKI i) ⟨z, hz, hzd⟩
    have hdm : MapsTo (fold ω c) (I d) (K (next i)) := hd ▸ (hI d).2.2.2.2
    refine ⟨d, ?_⟩
    by_cases hcn : c ∈ K (next i)
    · exact Subset.antisymm (fun w hw => N.cyc.prim i hcn (hdm hw)) hsubI
    · exact island_eq_fold (N.cyc.compact _) (N.cyc.conn _) (N.cyc.full _) hcn (hI d).2.1 hdm hsubI ⟨z, hz⟩ (N.cyc.image i)
  have hcrit : ∃ i, fold ω c (ω.symm 0) ∈ K i := by rw [fold_crit]; exact mem_iUnion.1 N.cyc.crit
  have hreach := reach_all (by have := N.three; omega) hP₀ H.pieces.bounded H' hP' hR he N.cyc.compact N.cyc.nonempty N.cyc.conn H.off N.cyc.disj (fun d => (hI d).2.2.2.2) hfib hKI hcrit hsys hx hy hinvar hisl N.cyc.image N.orb
  refine ⟨t, ht, n, q, L, N', xs, ys, ⟨hcard, hq, hsys, hmarks, hx, hy, hsame, hdist, fun i j δ h => hall i j δ h, hInv⟩, fun i => ?_⟩
  obtain ⟨ε, hε, h3⟩ := N.far 0 i
  exact exists_rayTo S hsys hmarks i hε (fun y hy hyK => ⟨h3 y hy, hyK⟩) (hreach i)

end Nest

end

end MLC.Waves
