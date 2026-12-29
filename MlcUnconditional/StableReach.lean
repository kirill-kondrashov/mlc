import MlcUnconditional.WideSystem

/-!
# The stable system of a primitive level, and its vertical arcs

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Sections 10 and 11. No code of Kurik, no result of Jaswal.

* **`exists_stable_reach`**: `K i` are at least three disjoint full continua in the filled Julia set of `z² + c`, permuted transitively by `f`, one of which contains `c` and has a connected preimage: the small Julia sets of a primitive level. There is a time `t ≤ 27 k` and a finite system of disjoint embedded perpendiculars that represents all classes that are wide at the time `t`, and every `K i` can be reached from outside without crossing the system.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Quadratic MLC.Tiles

noncomputable section

variable {c : ℂ} {k : ℕ} {K : Fin k → Set ℂ}

/-- The path `δ` from `K i` to `K j` is in a class that is wide at the time `t`, for the threshold `M`. -/
def WideAt (c : ℂ) (K : Fin k → Set ℂ) (t : ℕ) (M : ℝ≥0∞) (q : Fin k × Fin k × (ℝ → ℂ)) : Prop :=
  IsPath (surface c K ((1 / 2) ^ t)) (K q.1) (K q.2.1) q.2.2 ∧ (q.1 = q.2.1 → ¬ Trivial (surface c K ((1 / 2) ^ t)) (K q.1) q.2.2) ∧ M < pathWidth (surface c K ((1 / 2) ^ t)) (K q.1) (K q.2.1) q.2.2

/-- **The system is invariant**: each class contains a simple closed arc such that the image of each piece between visits of the preimages of the bushes is trivial, or is in a class of the system, in one of the two directions. -/
def InvariantSystem {α : Type*} (ω : ℂ ≃ₜ ℂ) (c : ℂ) (Y : Set ℂ) (P : ℂ → ℂ) (K : Fin k → Set ℂ) (Pa : Fin k → ℂ → ℂ) (xs ys : α → ℝ) (h h' : α → Fin k) : Prop :=
  ∀ a, ∃ γ, Bridge Y (K (h a)) (K (h' a)) γ ∧ SameLifts P (Pa (h a)) (Pa (h' a)) γ (arcPath P xs ys a) ∧ (∀ x ∈ Ioo (0 : ℝ) 1, fold ω c (γ x) ∉ ⋃ i, K i → fold ω c (γ x) ∈ Y) ∧
    ∀ (s v : ℝ) (i j : Fin k), 0 ≤ s → s < v → v ≤ 1 → fold ω c (γ s) ∈ K i → fold ω c (γ v) ∈ K j → MapsTo (fold ω c ∘ γ) (Ioo s v) Y → (i = j ∧ Trivial Y (K i) (fold ω c ∘ piece γ s v)) ∨
      ∃ a', (h a' = i ∧ h' a' = j ∧ SameLifts P (Pa i) (Pa j) (fold ω c ∘ piece γ s v) (arcPath P xs ys a')) ∨ (h' a' = i ∧ h a' = j ∧ SameLifts P (Pa i) (Pa j) (fold ω c ∘ piece γ s v) (rev (arcPath P xs ys a')))

/-- The path `γ` from `K i` to `K j` is in the class `a` of the system, in one of the two directions. -/
def SysClass {α : Type*} (P : ℂ → ℂ) (Pa : Fin k → ℂ → ℂ) (xs ys : α → ℝ) (h h' : α → Fin k) (a : α) (i j : Fin k) (γ : ℝ → ℂ) : Prop :=
  (h a = i ∧ h' a = j ∧ SameLifts P (Pa i) (Pa j) γ (arcPath P xs ys a)) ∨ (h' a = i ∧ h a = j ∧ SameLifts P (Pa i) (Pa j) γ (rev (arcPath P xs ys a)))

/-- **The system of the wide classes at the time `t`**: disjoint perpendiculars, one for each class `q a` that is wide for the threshold `M`. The system is invariant. -/
structure IsWideSystem (c : ℂ) (K : Fin k → Set ℂ) (P₀ : ℂ → ℂ) (Pa : Fin k → ℂ → ℂ) (t : ℕ) (M : ℝ≥0∞) {n : ℕ} (q : Fin n → Fin k × Fin k × (ℝ → ℂ)) (L N : Fin n → Seg) (xs ys : Fin n → ℝ) : Prop where
  card : n ≤ 27 * k
  wide : ∀ a, WideAt c K t M (q a)
  arcs : ArcSystem (P₀ ∘ uncayley) K L N xs ys (fun a => (q a).1) (fun a => (q a).2.1)
  marks : ∀ a, L a ∈ marks (P₀ ∘ uncayley) (range (withOuter c K 1)) ∧ N a ∈ marks (P₀ ∘ uncayley) (range (withOuter c K 1))
  first : ∀ a, InMark P₀ (Pa (q a).1) (xs a)
  second : ∀ a, InMark P₀ (Pa (q a).2.1) (ys a)
  same : ∀ a, SameLifts P₀ (Pa (q a).1) (Pa (q a).2.1) (arcPath P₀ xs ys a) (q a).2.2
  distinct : ∀ a b, a ≠ b → ((q a).1 = (q b).1 → (q a).2.1 = (q b).2.1 → ¬ SameLifts P₀ (Pa (q b).1) (Pa (q b).2.1) (q a).2.2 (q b).2.2) ∧ ((q a).1 = (q b).2.1 → (q a).2.1 = (q b).1 → ¬ SameLifts P₀ (Pa (q b).2.1) (Pa (q b).1) (q a).2.2 (rev (q b).2.2))
  all : ∀ i j δ, WideAt c K t M (i, j, δ) → ∃ a, SysClass P₀ Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) a i j δ
  inv : InvariantSystem (Homeomorph.refl ℂ) c (surface c K 1) P₀ K Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1)

/-- **The stable system of a primitive level, with vertical arcs.** -/
theorem exists_stable_reach (hc : c ∈ MandelbrotSet) (h3 : 3 ≤ k) (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hKJ : ∀ i, K i ⊆ MLC.Quadratic.K c) (hcv : c ∈ ⋃ i, K i) {next : Fin k → Fin k} (himg : ∀ i, fc c '' K i = K (next i)) (horb : ∀ i j, ∃ n, next^[n] i = j) (hprim : ∀ i, c ∈ K (next i) → fc c ⁻¹' K (next i) ⊆ K i) :
    ∃ (P₀ P₁ : ℂ → ℂ) (Pa : Fin k → ℂ → ℂ) (l : Fin (k + 1) → ℝ), HoleSystem (surface c K 1) (withOuter c K 1) (Fin.cons P₁ Pa) l 0 P₀ ∧ (∀ i, RingCov (surface c K 1) (K i) (Pa i)) ∧
      ∀ M : ℕ → ℝ≥0∞, (27 * k + 1 : ℕ) * ENNReal.ofReal (81 * Real.pi) + ENNReal.ofReal classError ≤ M 0 → (∀ t, (54 * k : ℕ) * (M t + ENNReal.ofReal (81 * Real.pi)) + ENNReal.ofReal classError ≤ M (t + 1)) → Monotone M →
        ∃ t ≤ 27 * k, ∃ (n : ℕ) (q : Fin n → Fin k × Fin k × (ℝ → ℂ)) (L N : Fin n → Seg) (xs ys : Fin n → ℝ), IsWideSystem c K P₀ Pa t (M t) q L N xs ys ∧
          ∀ i, (closure (outer (sysSet (P₀ ∘ uncayley) K xs ys)) ∩ K i).Nonempty := by
  classical
  have hinv : MapsTo (fc c) (⋃ i, K i) (⋃ i, K i) := fun z hz => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨next i, himg i ▸ mem_image_of_mem _ hi⟩
  obtain ⟨k', I, b, P, Pa, hk', hI, hId, hfib, hP, hR, hstab⟩ := exists_stable_system_green hc h3 hK hKc hKf hKn hKd hKJ hinv hcv
  have hG0 : ∀ z ∈ MLC.Quadratic.K c, green_function c z = 0 := fun z hz => (green_function_eq_zero_iff_mem_K c z).2 hz
  have hgf : ∀ z, green_function c (fc c z) = 2 * green_function c z := fun z => by
    have := MLC.Quadratic.green_iterate (c := c) 1 z
    rwa [Function.iterate_one, pow_one] at this
  have hKs : ∀ {s : ℝ}, 0 < s → ∀ i, K i ⊆ {z | green_function c z < s} := fun {s} hs i z hz => by show green_function c z < s; rw [hG0 z (hKJ i hz)]; exact hs
  have hIG : ∀ a, ∀ z ∈ I a, green_function c z = 0 := fun a z hz => by
    have h1 := hG0 _ (hKJ _ ((hI a).2.2.2.2 hz))
    rw [hgf] at h1; linarith
  have hIJ : ∀ a, I a ⊆ MLC.Quadratic.K c := fun a z hz => (green_function_eq_zero_iff_mem_K c z).1 (hIG a z hz)
  have hIs : ∀ {s : ℝ}, 0 < s → ∀ a, I a ⊆ {z | green_function c z < s} := fun {s} hs a z hz => by show green_function c z < s; rw [hIG a z hz]; exact hs
  have hIU : ∀ z, fc c z ∈ ⋃ i, K i ↔ z ∈ ⋃ a, I a := fun z => by
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨a, -, ha⟩ := hfib i z hi
      exact mem_iUnion.2 ⟨a, ha⟩
    · intro h
      obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨b a, (hI a).2.2.2.2 ha⟩
  have hpre : ∀ s : ℝ, fc c ⁻¹' surface c K (2 * s) = surface c I s := fun s => by
    ext z
    show (green_function c (fc c z) < 2 * s ∧ fc c z ∉ ⋃ i, K i) ↔ (green_function c z < s ∧ z ∉ ⋃ a, I a)
    rw [hIU, hgf]
    exact and_congr_left fun _ => by constructor <;> intro h <;> linarith
  have hKI : ∀ i, K i ⊆ ⋃ a, I a := fun i z hz => (hIU z).1 (hinv (mem_iUnion.2 ⟨i, hz⟩))
  -- the first surface, with the given annular coverings
  obtain ⟨z₀, Pa₀, H₀⟩ := holedDomain_green hc h3 hK hKc hKf hKn hKd one_pos (hKs one_pos)
  have H : HoledDomain (surface c K 1) {z | 1 ≤ green_function c z} K z₀ Pa := ⟨H₀.three, H₀.isOpen, H₀.connY, H₀.compact, H₀.nonempty, H₀.off, H₀.disj, hR, H₀.pieces⟩
  obtain ⟨P₁, P₀, l, S⟩ := exists_outerSystem hc (by omega) hK hKn hKd hKJ one_pos H.connY hR
  have hP₀ : Dom (surface c K 1) P₀ := S.dom
  have hk3 : 3 ≤ k' := by
    -- every bush is in an island, and different bushes are in different ones
    have h1 : ∀ i : Fin k, ∃ a, b a = i := fun i => by
      obtain ⟨z, hz⟩ := (hKn i).nonempty
      obtain ⟨w, rfl⟩ := exists_fc_eq c z
      obtain ⟨a, ha, -⟩ := hfib i w hz; exact ⟨a, ha⟩
    have h2 := Fintype.card_le_of_surjective b h1
    rw [Fintype.card_fin, Fintype.card_fin] at h2; omega
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨z₀', Pa', H'⟩ := holedDomain_green hc hk3 (fun a => (hI a).1) (fun a => (hI a).2.1) (fun a => (hI a).2.2.1) (fun a => (hI a).2.2.2.1) hId hhalf (hIs hhalf)
  have hfc0 : fc c 0 = c := by rw [fc_eq]; ring
  have hpre1 : fc c ⁻¹' surface c K 1 = surface c I (1 / 2) := by have := hpre (1 / 2); rwa [mul_one_div_cancel two_ne_zero] at this
  obtain ⟨P', hP'c, he⟩ := exists_cover_preimage (f := fc c) hP₀ (differentiable_fc c) (fun w => exists_fc_eq c w) (fun y hy h0 => by
      have h1 : deriv (fc c) y = 2 * y := by
        have e : fc c = fun z => z ^ 2 + c := funext fun z => fc_eq c z
        rw [e]; simp
      rw [h1] at h0
      have h2 : y = 0 := by simpa using h0
      rw [h2, hfc0] at hy
      exact hy.2 hcv) (by
      have h1 := isCoveringMapOn_iterate c 1 (isOpen_surface (c := c) hK 1) fun j hj hj1 h => by
        have : j = 1 := by omega
        subst this
        rw [Function.iterate_one, hfc0] at h
        exact h.2 hcv
      rwa [Function.iterate_one] at h1) (fun z hz => by
      have hz' : green_function c (fc c z) < 1 ∧ fc c z ∉ ⋃ i, K i := hz
      rw [hgf] at hz'
      exact ⟨by show green_function c z < 1; linarith [green_function_nonneg c z], fun h => hz'.2 (hinv h)⟩)
  rw [hpre1] at hP'c
  have hP' : Dom (surface c I (1 / 2)) P' := ⟨H'.isOpen, H'.connY, hP'c⟩
  refine ⟨P₀, P₁, Pa, l, S, hR, fun M hM0 hM hMm => ?_⟩
  obtain ⟨t, ht, hst⟩ := hstab M hM0 hM hMm
  refine ⟨t, ht, ?_⟩
  set r : ℝ := (1 / 2) ^ t with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hrs : (1 / 2 : ℝ) ^ (t + 1) = r / 2 := by rw [pow_succ, hr]; ring
  -- the smaller surfaces
  have hsub : surface c K r ⊆ surface c K 1 := fun z hz => ⟨lt_of_lt_of_le (show green_function c z < r from hz.1) hr1, hz.2⟩
  have hesc : Escapes (surface c K 1) (surface c K r) := escapes_green hc hKJ hr0
  obtain ⟨z₁, Pa₁, H₁⟩ := holedDomain_green hc h3 hK hKc hKf hKn hKd hr0 (hKs hr0)
  have hne₁ : (surface c K r).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h1 : {z | green_function c z < r} ⊆ ⋃ i, K i := fun z hz => by
      by_contra h2
      have : z ∈ surface c K r := ⟨hz, h2⟩
      rw [h] at this; exact this
    have h2 : {z | green_function c z < r} = ⋃ i, K i := h1.antisymm (iUnion_subset fun i => hKs hr0 i)
    have h4 : IsClopen {z | green_function c z < r} := ⟨by rw [h2]; exact (isCompact_iUnion hK).isClosed, isOpen_lt (continuous_green_function c) continuous_const⟩
    have h5 := h4.eq_univ ⟨0, by show green_function c 0 < r; rw [hG0 0 (zero_mem_K hc)]; exact hr0⟩
    exact NormedSpace.unbounded_univ ℝ ℂ (h5 ▸ isBounded_sublevel (c := c) r)
  obtain ⟨y₁, hy₁⟩ := hne₁
  obtain ⟨Q₁, hQ₁, -⟩ := exists_discCov_at H₁.isOpen H₁.pieces.bounded hy₁
  have hD₁ : Dom (surface c K r) Q₁ := ⟨H₁.isOpen, H₁.connY, hQ₁⟩
  have hfar : ∀ i, ∃ ε > 0, ∀ y ∈ surface c K 1, infDist y (K i) < ε → y ∈ surface c K r := fun i => by
    obtain ⟨ε, hε, h1⟩ := (hK i).exists_thickening_subset_open (isOpen_lt (continuous_green_function c) continuous_const) (hKs hr0 i)
    exact ⟨ε, hε, fun y hy hlt => ⟨h1 ((mem_thickening_iff_infDist_lt (hKn i).nonempty).2 hlt), hy.2⟩⟩
  have hpathup : ∀ {i j : Fin k} {δ : ℝ → ℂ}, IsPath (surface c K r) (K i) (K j) δ → IsPath (surface c K 1) (K i) (K j) δ := fun {i j δ} h => ⟨h.cont, h.maps.mono_right hsub, h.first, h.last⟩
  -- the wide classes at the time `t` are wide in the first surface
  have hD : ∀ q ∈ {q | WideAt c K t (M t) q}, IsPath (surface c K 1) (K q.1) (K q.2.1) q.2.2 ∧ (q.1 = q.2.1 → ¬ Trivial (surface c K 1) (K q.1) q.2.2) ∧ (27 * k + 1 : ℕ) * ENNReal.ofReal (81 * Real.pi) + ENNReal.ofReal classError < pathWidth (surface c K 1) (K q.1) (K q.2.1) q.2.2 := by
    rintro ⟨i, j, δ⟩ ⟨h1, h2, h4⟩
    refine ⟨hpathup h1, fun e h => ?_, hM0.trans_lt ((hMm (Nat.zero_le t)).trans_lt (h4.trans_le (pathWidth_le_of_subdomain hP₀ hsub hesc (hR _) (hR _))))⟩
    have e' : i = j := e
    subst e'
    obtain ⟨ε, hε, h5⟩ := hfar i
    exact h2 rfl (h.of_larger hP₀ hD₁ hsub hesc (hR i) (H₁.ringCov i) hε h5 h1)
  obtain ⟨n, q, L, N, xs, ys, hcard, hq, hsys, hmarks, hx, hy, hsame, hdist, hall⟩ := exists_wide_system H S hD
  -- the classes do not depend on the covering
  have hch : ∀ {i j : Fin k} {δ₁ δ₂ : ℝ → ℂ}, IsPath (surface c K 1) (K i) (K j) δ₁ → IsPath (surface c K 1) (K i) (K j) δ₂ → SameLifts P (Pa i) (Pa j) δ₁ δ₂ → SameLifts P₀ (Pa i) (Pa j) δ₁ δ₂ := fun {i j δ₁ δ₂} g1 g2 => by
    obtain ⟨l₁, r1⟩ := (hR i).ring
    obtain ⟨l₂, r2⟩ := (hR j).ring
    exact (sameLifts_iff hP₀.cov hP.cov hP₀.isOpen hP₀.isOpen hP₀.conn hP₀.conn Subset.rfl escapes_self (hR i).cov (hR j).cov (hR i).cov (hR j).cov r1 r2 r1 r2 one_pos (fun y hy _ => hy) g1.maps g2.maps).1
  -- the system is invariant
  have hinvar : ∀ u, Invariant (fc c) P₀ (surface c K 1) (surface c I (1 / 2)) K I Pa b xs ys (fun a => (q a).1) (fun a => (q a).2.1) u := by
    intro u a _ _
    obtain ⟨h1, h2, h4⟩ := hq a
    obtain ⟨γ, g1, g2, -, g4⟩ := hst (q a).1 (q a).2.1 (q a).2.2 h1 h2 h4
    have hγs : ∀ x ∈ Ioo (0 : ℝ) 1, green_function c (γ x) < r / 2 := fun x hx => by
      have : green_function c (γ x) < (1 / 2) ^ (t + 1) := (g1.maps hx).1
      rwa [hrs] at this
    have hγ1 : Bridge (surface c K 1) (K (q a).1) (K (q a).2.1) γ := ⟨g1.cont, g1.first, g1.last, fun x hx => ⟨by show green_function c (γ x) < 1; have := hγs x hx; linarith, (g1.maps hx).2⟩, g1.inj⟩
    refine ⟨γ, hγ1, (hch hγ1.isPath (hpathup h1) g2).trans hP₀.cov (hR _) (hR _) (hsame a).symm, fun x hx hxI => ⟨by show green_function c (γ x) < 1 / 2; have := hγs x hx; linarith, hxI⟩, fun s v d d' h0 hsv hv1 hs hv hmap => ?_⟩
    have hmap' : MapsTo γ (Ioo s v) (fc c ⁻¹' surface c K r) := fun x hx => by
      have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt hx.1, hx.2.trans_le hv1⟩
      refine ⟨by show green_function c (fc c (γ x)) < r; rw [hgf]; have := hγs x hx1; linarith, fun h => ?_⟩
      exact (hmap hx).2 ((hIU _).1 h)
    rcases g4 s v d d' h0 hsv hv1 hs hv hmap' with ⟨e1, htr⟩ | ⟨w1, w2, w3⟩
    · left
      refine ⟨e1, ?_⟩
      subst e1
      have e2 : fc c ⁻¹' surface c K r = surface c I (r / 2) := by have := hpre (r / 2); rwa [mul_div_cancel₀ r two_ne_zero] at this
      change Trivial (fc c ⁻¹' surface c K r) (I d) (piece γ s v) at htr
      rw [e2] at htr
      have hsub' : surface c I (r / 2) ⊆ surface c I (1 / 2) := fun z hz => ⟨by have : green_function c z < r / 2 := hz.1; show green_function c z < 1 / 2; linarith, hz.2⟩
      exact htr.of_subdomain hP' hsub' (escapes_green hc hIJ (by positivity)) (H'.ringCov d) (hγ1.piece h0 hsv hv1 hs hv hmap).isPath
    · right
      obtain ⟨a', h5 | h5⟩ := hall (b d) (b d') (fc c ∘ piece γ s v) ⟨w1, w2, w3⟩
      · exact ⟨a', .inl h5⟩
      · exact ⟨a', .inr h5⟩
  -- the same without the islands
  have hInv : InvariantSystem (Homeomorph.refl ℂ) c (surface c K 1) P₀ K Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) := by
    intro a
    obtain ⟨u, hu1, hu2⟩ := H.exists_third (q a).1 (q a).2.1
    obtain ⟨γ, g1, g2, g3, g4⟩ := hinvar _ a hu1 hu2
    refine ⟨γ, g1, g2, fun x hx h1 => ?_, fun s v i j h0 hsv hv1 hs hv hm => ?_⟩
    · have h2 := g3 x hx fun h2 => h1 ((hIU _).2 h2)
      rw [← hpre1] at h2; exact h2
    · obtain ⟨d, rfl, hsd⟩ := hfib i _ hs
      obtain ⟨d', rfl, hvd⟩ := hfib j _ hv
      have hm' : MapsTo γ (Ioo s v) (surface c I (1 / 2)) := fun x hx => by rw [← hpre1]; exact hm hx
      rcases g4 s v d d' h0 hsv hv1 hsd hvd hm' with ⟨e, htr⟩ | h
      · subst e
        exact .inl ⟨rfl, Trivial.image hP₀ (continuous_fc' c) he hP' (H'.compact d) (H'.nonempty d) (hI d).2.2.2.2 (hR _) (H'.ringCov d) (g1.piece h0 hsv hv1 hsd hvd hm').isPath htr⟩
      · exact .inr h
  -- the bushes are islands
  have hisl : ∀ i, ∃ d, I d = K i := by
    intro i
    obtain ⟨z, hz⟩ := (hKn i).nonempty
    have hfz : fc c z ∈ K (next i) := himg i ▸ mem_image_of_mem _ hz
    obtain ⟨d, hd, hzd⟩ := hfib (next i) z hfz
    have hsubI : K i ⊆ I d := subset_one (fun a => (hI a).1.isClosed) hId (hKc i) (hKI i) ⟨z, hz, hzd⟩
    have hdm : MapsTo (fc c) (I d) (K (next i)) := hd ▸ (hI d).2.2.2.2
    refine ⟨d, ?_⟩
    by_cases hcn : c ∈ K (next i)
    · exact Subset.antisymm (fun w hw => hprim i hcn (hdm hw)) hsubI
    · exact island_eq (hK _) (hKc _) (hKf _) hcn (hI d).2.1 hdm hsubI ⟨z, hz⟩ (himg i)
  have hcrit : ∃ i, fc c 0 ∈ K i := by rw [hfc0]; exact mem_iUnion.1 hcv
  refine ⟨n, q, L, N, xs, ys, ⟨hcard, hq, hsys, hmarks, hx, hy, hsame, hdist, fun i j δ h => hall i j δ h, hInv⟩, ?_⟩
  have hcrit' : ∃ i, fold (Homeomorph.refl ℂ) c ((Homeomorph.refl ℂ).symm 0) ∈ K i := hcrit
  exact reach_all (ω := Homeomorph.refl ℂ) (c := c) (by omega) hP₀ H.pieces.bounded H' hP' hR he hK (fun i => (hKn i).nonempty) hKc H.off hKd (fun d => (hI d).2.2.2.2) hfib hKI hcrit' hsys hx hy hinvar hisl himg horb

end

end MLC.Waves
