import MlcUnconditional.PathCriterion

/-!
# Homotopies of paths, piece by piece

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "Invariant markings". No code of Kurik, no result of Jaswal.

* `Htpy.map`, `Cell.htpy`: homotopies under continuous maps, and in a set that is homeomorphic to a convex set.
* `piece γ a b`: the part of a path between two times; `Htpy.concat`.
* **`pieces`**: a relation between times that can be composed at good points holds for a whole path, if it holds for the parts in the sets of an open cover, and the points in two sets of the cover are good.
* **`exists_push`**: a path can be pushed out of a part of a set of cells.
-/

open Set Filter Topology Complex

local notation "𝕀" => unitInterval

namespace MLC.Qc

noncomputable section

/-- A homotopy under a map that is continuous off the avoided set. -/
lemma Htpy.map {P P' : Set ℂ} {α β : 𝕀 → ℂ} (h : Htpy P α β) (h0 : α 0 ∉ P) (h1 : α 1 ∉ P) {G : ℂ → ℂ} (hG : ContinuousOn G Pᶜ) (hm : MapsTo G Pᶜ P'ᶜ) : Htpy P' (G ∘ α) (G ∘ β) := by
  obtain ⟨F, a, b, c, d, e⟩ := h
  have hF : ∀ p, F p ∈ Pᶜ := fun ⟨u, t⟩ => by
    by_cases ht0 : t = 0
    · rw [ht0, c]; exact h0
    by_cases ht1 : t = 1
    · rw [ht1, d]; exact h1
    exact e u t ht0 ht1
  exact ⟨⟨fun p => G (F p), hG.comp_continuous F.continuous hF⟩, fun t => congrArg G (a t), fun t => congrArg G (b t), fun u => congrArg G (c u), fun u => congrArg G (d u), fun u t _ _ => hm (hF _)⟩

lemma Htpy.symm {P : Set ℂ} {α β : 𝕀 → ℂ} (h : Htpy P α β) : Htpy P β α := by
  obtain ⟨F, a, b, c, d, e⟩ := h
  have h0 : β 0 = α 0 := by rw [← b, c]
  have h1 : β 1 = α 1 := by rw [← b, d]
  exact ⟨⟨fun p => F (unitInterval.symm p.1, p.2), by fun_prop⟩, fun t => by simp [b], fun t => by simp [a], fun u => by simp [c, h0], fun u => by simp [d, h1], fun u t => e _ t⟩

/-- A set that is homeomorphic to a convex set. -/
def Cell (S : Set ℂ) : Prop := ∃ (κ κ' : ℂ → ℂ) (C : Set ℂ), Convex ℝ C ∧ ContinuousOn κ C ∧ MapsTo κ C S ∧ ContinuousOn κ' S ∧ MapsTo κ' S C ∧ ∀ z ∈ S, κ (κ' z) = z

/-- **In a cell all paths with the same ends are homotopic.** -/
lemma Cell.htpy {S P : Set ℂ} (hS : Cell S) (hP : Disjoint S P) {α β : 𝕀 → ℂ} (hα : Continuous α) (hβ : Continuous β) (mα : ∀ t, α t ∈ S) (mβ : ∀ t, β t ∈ S) (h0 : α 0 = β 0) (h1 : α 1 = β 1) : Htpy P α β := by
  obtain ⟨κ, κ', C, hC, a, b, c, d, e⟩ := hS
  have cα : Continuous fun t => κ' (α t) := c.comp_continuous hα mα
  have cβ : Continuous fun t => κ' (β t) := c.comp_continuous hβ mβ
  have hm : ∀ p : 𝕀 × 𝕀, (1 - ((p.1 : ℝ) : ℂ)) * κ' (α p.2) + ((p.1 : ℝ) : ℂ) * κ' (β p.2) ∈ C := fun p => by
    have := hC (d (mα p.2)) (d (mβ p.2)) (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring)
    simpa [Complex.real_smul] using this
  refine ⟨⟨fun p => κ ((1 - ((p.1 : ℝ) : ℂ)) * κ' (α p.2) + ((p.1 : ℝ) : ℂ) * κ' (β p.2)), a.comp_continuous ((continuous_const.sub (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))).mul (cα.comp continuous_snd) |>.add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul (cβ.comp continuous_snd))) hm⟩, fun t => ?_, fun t => ?_, fun u => ?_, fun u => ?_, fun u t _ _ h => ?_⟩
  · simp [e _ (mα t)]
  · simp [e _ (mβ t)]
  · show κ _ = _
    rw [← h0, ← add_mul, sub_add_cancel, one_mul, e _ (mα 0)]
  · show κ _ = _
    rw [← h1, ← add_mul, sub_add_cancel, one_mul, e _ (mα 1)]
  · exact disjoint_left.1 hP (b (hm (u, t))) h

lemma Cell.image {S S' : Set ℂ} (hS : Cell S) {G G' : ℂ → ℂ} (hG : ContinuousOn G S) (mG : MapsTo G S S') (hG' : ContinuousOn G' S') (mG' : MapsTo G' S' S) (h : ∀ z ∈ S', G (G' z) = z) : Cell S' := by
  obtain ⟨κ, κ', C, hC, a, b, c, d, e⟩ := hS
  exact ⟨G ∘ κ, κ' ∘ G', C, hC, hG.comp a b, mG.comp b, c.comp hG' mG', d.comp mG', fun z hz => by simp only [Function.comp_apply]; rw [e _ (mG' hz), h z hz]⟩

/-- The part of a path between two times. -/
def piece (γ : ℝ → ℂ) (a b : ℝ) : 𝕀 → ℂ := fun t => γ (a + t * (b - a))

lemma piece_zero (γ : ℝ → ℂ) (a b : ℝ) : piece γ a b 0 = γ a := by simp [piece]
lemma piece_one (γ : ℝ → ℂ) (a b : ℝ) : piece γ a b 1 = γ b := by simp [piece]

lemma piece_time {a b : ℝ} (hab : a ≤ b) (t : 𝕀) : a + t * (b - a) ∈ Icc a b := by
  have h1 := t.2.1
  have h2 := t.2.2
  constructor <;> nlinarith

lemma exists_time {a b s : ℝ} (hab : a < b) (hs : s ∈ Icc a b) : ∃ t : 𝕀, a + t * (b - a) = s := by
  have h : 0 < b - a := by linarith
  refine ⟨⟨(s - a) / (b - a), div_nonneg (by linarith [hs.1]) h.le, by rw [div_le_one h]; linarith [hs.2]⟩, ?_⟩
  simp only; field_simp; ring

/-- **Two homotopies one after the other.** -/
lemma Htpy.concat {P : Set ℂ} {α β : ℝ → ℂ} {a b c : ℝ} (hab : a < b) (hbc : b < c) (hb : α b ∉ P) (h : Htpy P (piece α a b) (piece β a b)) (h' : Htpy P (piece α b c) (piece β b c)) : Htpy P (piece α a c) (piece β a c) := by
  obtain ⟨F, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨F', b1, b2, b3, b4, b5⟩ := h'
  have d1 : 0 < b - a := by linarith
  have d2 : 0 < c - b := by linarith
  let s : 𝕀 × 𝕀 → ℝ := fun p => a + p.2 * (c - a)
  have sc : Continuous s := by fun_prop
  let l : ℝ → 𝕀 := fun x => projIcc 0 1 zero_le_one ((x - a) / (b - a))
  let l' : ℝ → 𝕀 := fun x => projIcc 0 1 zero_le_one ((x - b) / (c - b))
  have lc : Continuous l := continuous_projIcc.comp (by fun_prop)
  have lc' : Continuous l' := continuous_projIcc.comp (by fun_prop)
  have lv : ∀ x ∈ Icc a b, ((l x : 𝕀) : ℝ) = (x - a) / (b - a) := fun x hx => by
    show ((projIcc (0 : ℝ) 1 zero_le_one ((x - a) / (b - a)) : 𝕀) : ℝ) = _
    rw [projIcc_of_mem zero_le_one ⟨div_nonneg (by linarith [hx.1]) d1.le, by rw [div_le_one d1]; linarith [hx.2]⟩]
  have lv' : ∀ x ∈ Icc b c, ((l' x : 𝕀) : ℝ) = (x - b) / (c - b) := fun x hx => by
    show ((projIcc (0 : ℝ) 1 zero_le_one ((x - b) / (c - b)) : 𝕀) : ℝ) = _
    rw [projIcc_of_mem zero_le_one ⟨div_nonneg (by linarith [hx.1]) d2.le, by rw [div_le_one d2]; linarith [hx.2]⟩]
  have lb : l b = 1 := Subtype.ext (by rw [lv b ⟨hab.le, le_rfl⟩, div_self d1.ne']; rfl)
  have lb' : l' b = 0 := Subtype.ext (by rw [lv' b ⟨le_rfl, hbc.le⟩, sub_self, zero_div]; rfl)
  have pl : ∀ (γ : ℝ → ℂ) x, x ∈ Icc a b → piece γ a b (l x) = γ x := fun γ x hx => by
    rw [piece, lv x hx]; congr 1; field_simp; ring
  have pl' : ∀ (γ : ℝ → ℂ) x, x ∈ Icc b c → piece γ b c (l' x) = γ x := fun γ x hx => by
    rw [piece, lv' x hx]; congr 1; field_simp; ring
  have hs : ∀ t : 𝕀, a + t * (c - a) ∈ Icc a c := piece_time (hab.trans hbc).le
  let G : 𝕀 × 𝕀 → ℂ := fun p => if s p ≤ b then F (p.1, l (s p)) else F' (p.1, l' (s p))
  have Gc : Continuous G := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) sc continuous_const fun p hp => ?_
    rw [hp, lb, lb', a4, b3, piece_one, piece_zero]
  have G1 : ∀ (u t : 𝕀), a + (t : ℝ) * (c - a) ≤ b → G (u, t) = F (u, l (a + t * (c - a))) := fun u t h => ite_eq_left h
  have G2 : ∀ (u t : 𝕀), ¬ a + (t : ℝ) * (c - a) ≤ b → G (u, t) = F' (u, l' (a + t * (c - a))) := fun u t h => ite_eq_right h
  refine ⟨⟨G, Gc⟩, fun t => ?_, fun t => ?_, fun u => ?_, fun u => ?_, fun u t h0 h1 => ?_⟩
  · show G (0, t) = α (a + t * (c - a))
    by_cases h : a + (t : ℝ) * (c - a) ≤ b
    · rw [G1 _ _ h, a1, pl _ _ ⟨(hs t).1, h⟩]
    · rw [G2 _ _ h, b1, pl' _ _ ⟨(not_le.1 h).le, (hs t).2⟩]
  · show G (1, t) = β (a + t * (c - a))
    by_cases h : a + (t : ℝ) * (c - a) ≤ b
    · rw [G1 _ _ h, a2, pl _ _ ⟨(hs t).1, h⟩]
    · rw [G2 _ _ h, b2, pl' _ _ ⟨(not_le.1 h).le, (hs t).2⟩]
  · have e : a + ((0 : 𝕀) : ℝ) * (c - a) = a := by simp
    have e2 : l a = 0 := Subtype.ext (by rw [lv a ⟨le_rfl, hab.le⟩, sub_self, zero_div]; rfl)
    show G (u, 0) = _
    rw [G1 _ _ (by rw [e]; exact hab.le), e, e2, a3, piece_zero, piece_zero]
  · have e : a + ((1 : 𝕀) : ℝ) * (c - a) = c := by simp
    have e2 : l' c = 1 := Subtype.ext (by rw [lv' c ⟨hbc.le, le_rfl⟩, div_self d2.ne']; rfl)
    show G (u, 1) = _
    rw [G2 _ _ (by rw [e]; exact not_le.2 hbc), e, e2, b4, piece_one, piece_one]
  · show G (u, t) ∉ P
    have t0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
    have t1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
    by_cases h : a + (t : ℝ) * (c - a) ≤ b
    · rw [G1 _ _ h]
      by_cases hl : l (a + t * (c - a)) = 1
      · rw [hl, a4, piece_one]; exact hb
      · refine a5 _ _ (fun hl0 => ?_) hl
        have h2 := lv _ ⟨(hs t).1, h⟩
        rw [hl0] at h2
        have h3 : (a + (t : ℝ) * (c - a) - a) / (b - a) = 0 := h2.symm
        rw [div_eq_zero_iff] at h3
        rcases h3 with h3 | h3 <;> nlinarith
    · rw [G2 _ _ h]
      by_cases hl : l' (a + t * (c - a)) = 0
      · rw [hl, b3, piece_zero]; exact hb
      · refine b5 _ _ hl fun hl1 => ?_
        have h2 := lv' _ ⟨(not_le.1 h).le, (hs t).2⟩
        rw [hl1] at h2
        have h3 : (a + (t : ℝ) * (c - a) - b) / (c - b) = 1 := h2.symm
        rw [div_eq_one_iff_eq d2.ne'] at h3
        nlinarith

/-- **Piece by piece.** -/
theorem pieces {γ : ℝ → ℂ} (hγ : Continuous γ) {ι : Type*} {U : ι → Set ℂ} (hU : ∀ i, IsOpen (U i)) (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, γ t ∈ U i) {E : Set ℂ} (hE : ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U i → γ t ∈ U j → γ t ∈ E)
    {R : ℝ → ℝ → Prop} (conc : ∀ a b c, 0 ≤ a → a < b → b < c → c ≤ 1 → γ a ∈ E → γ b ∈ E → R a b → R b c → R a c) (base : ∀ i a b, 0 ≤ a → a < b → b ≤ 1 → γ a ∈ E → γ b ∈ E → (∀ t ∈ Icc a b, γ t ∈ U i) → R a b) (h0 : γ 0 ∈ E) (h1 : γ 1 ∈ E) : R 0 1 := by
  obtain ⟨τ, τ0, τm, ⟨n, hn⟩, hτ⟩ := exists_monotone_Icc_subset_open_cover_Icc (a := (0 : ℝ)) (b := 1) zero_le_one (c := fun i => Subtype.val ⁻¹' (γ ⁻¹' U i)) (fun i => ((hU i).preimage hγ).preimage continuous_subtype_val) fun t _ => mem_iUnion.2 (hc t t.2)
  have hτ' : ∀ k, ∃ i, ∀ t ∈ Icc (τ k : ℝ) (τ (k + 1)), γ t ∈ U i := fun k => by
    obtain ⟨i, hi⟩ := hτ k
    exact ⟨i, fun t ht => hi (show (⟨t, (τ k).2.1.trans ht.1, ht.2.trans (τ (k + 1)).2.2⟩ : Icc (0 : ℝ) 1) ∈ Icc (τ k) (τ (k + 1)) from ht)⟩
  -- the last break point and the set of the piece after it
  have key : ∀ k, ∃ (s : ℝ) (i : ι), 0 ≤ s ∧ s ≤ τ k ∧ γ s ∈ E ∧ (s = 0 ∨ R 0 s) ∧ ∀ t ∈ Icc s (τ k : ℝ), γ t ∈ U i := fun k => by
    induction k with
    | zero =>
      obtain ⟨i, hi⟩ := hc 0 ⟨le_rfl, zero_le_one⟩
      exact ⟨0, i, le_rfl, by rw [τ0], h0, .inl rfl, fun t ht => by
        rw [τ0] at ht
        have : t = 0 := le_antisymm ht.2 ht.1
        rw [this]; exact hi⟩
    | succ k ih =>
      obtain ⟨s, i, s0, sk, sE, sR, si⟩ := ih
      obtain ⟨j, hj⟩ := hτ' k
      have hk : (τ k : ℝ) ≤ τ (k + 1) := τm (Nat.le_succ k)
      by_cases hij : i = j
      · subst hij
        exact ⟨s, i, s0, sk.trans hk, sE, sR, fun t ht => (le_total t (τ k)).elim (fun h => si t ⟨ht.1, h⟩) fun h => hj t ⟨h, ht.2⟩⟩
      · have hE' : γ (τ k) ∈ E := hE i j hij _ (τ k).2 (si _ ⟨sk, le_rfl⟩) (hj _ ⟨le_rfl, hk⟩)
        refine ⟨τ k, j, (τ k).2.1, hk, hE', ?_, hj⟩
        rcases sk.eq_or_lt with h | h
        · rw [← h]; exact sR
        · have r1 := base i s (τ k) s0 h (τ k).2.2 sE hE' si
          rcases sR with rfl | sR
          · exact .inr r1
          · rcases s0.eq_or_lt with rfl | hs
            · exact .inr r1
            · exact .inr (conc 0 s _ le_rfl hs h (τ k).2.2 h0 sE sR r1)
  obtain ⟨s, i, s0, sn, sE, sR, si⟩ := key n
  have hn1 : (τ n : ℝ) = 1 := by rw [hn n le_rfl]
  rw [hn1] at sn si
  rcases sn.eq_or_lt with rfl | hs1
  · rcases sR with h | h
    · exact absurd h one_ne_zero
    · exact h
  · have r1 := base i s 1 s0 hs1 le_rfl sE h1 si
    rcases sR with rfl | sR
    · exact r1
    · rcases s0.eq_or_lt with rfl | hs
      · exact r1
      · exact conc 0 s 1 le_rfl hs hs1 le_rfl h0 sE sR r1

/-- **Pushing a path out of a part of disjoint sets.** The sets `X i` are open and disjoint, and the path is pushed out of the closed set `⋃ X₁ i`. The images under every map `Φ` that takes paths in `X i` with the same ends to homotopic paths are homotopic. -/
theorem exists_push {γ : ℝ → ℂ} (hγ : Continuous γ) {ι : Type*} {X X₁ : ι → Set ℂ} (Xo : ∀ i, IsOpen (X i)) (Xd : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (Xc : IsClosed (⋃ i, X₁ i)) (Xs : ∀ i, X₁ i ⊆ X i) (Xp : ∀ i, IsPathConnected (X i \ X₁ i)) (h0 : γ 0 ∉ ⋃ i, X₁ i) (h1 : γ 1 ∉ ⋃ i, X₁ i) :
    ∃ δ : ℝ → ℂ, Continuous δ ∧ δ 0 = γ 0 ∧ δ 1 = γ 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, δ t ∉ ⋃ i, X₁ i ∧ (δ t ∈ γ '' Icc 0 1 ∨ ∃ i, δ t ∈ X i)) ∧
      ∀ (Φ : ℂ → ℂ) (O : Set ℂ), ContinuousOn Φ (γ '' Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, Φ (γ t) ∉ O) →
        (∀ i (α β : 𝕀 → ℂ), Continuous α → Continuous β → (∀ t, α t ∈ X i ∩ γ '' Icc 0 1) → (∀ t, β t ∈ X i \ X₁ i) → α 0 = β 0 → α 1 = β 1 → Htpy O (Φ ∘ α) (Φ ∘ β)) → Htpy O (piece (Φ ∘ γ) 0 1) (piece (Φ ∘ δ) 0 1) := by
  classical
  let U : Option ι → Set ℂ := fun o => o.elim (⋃ i, X₁ i)ᶜ X
  let R : ℝ → ℝ → Prop := fun a b => ∃ δ : ℝ → ℂ, Continuous δ ∧ δ a = γ a ∧ δ b = γ b ∧ (∀ t ∈ Icc a b, δ t ∉ ⋃ i, X₁ i ∧ (δ t ∈ γ '' Icc 0 1 ∨ ∃ i, δ t ∈ X i)) ∧
      ∀ (Φ : ℂ → ℂ) (O : Set ℂ), ContinuousOn Φ (γ '' Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, Φ (γ t) ∉ O) →
        (∀ i (α β : 𝕀 → ℂ), Continuous α → Continuous β → (∀ t, α t ∈ X i ∩ γ '' Icc 0 1) → (∀ t, β t ∈ X i \ X₁ i) → α 0 = β 0 → α 1 = β 1 → Htpy O (Φ ∘ α) (Φ ∘ β)) → Htpy O (piece (Φ ∘ γ) a b) (piece (Φ ∘ δ) a b)
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ o, γ t ∈ U o := fun t _ => by
    by_cases h : γ t ∈ ⋃ i, X₁ i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact ⟨some i, Xs i hi⟩
    · exact ⟨none, h⟩
  refine pieces hγ (U := U) (fun o => ?_) hc (E := (⋃ i, X₁ i)ᶜ) (fun o o' hoo t _ ho ho' => ?_) (R := R) ?_ ?_ h0 h1
  · cases o with
    | none => exact Xc.isOpen_compl
    | some i => exact Xo i
  · cases o with
    | none => exact ho
    | some i =>
      cases o' with
      | none => exact ho'
      | some j => exact absurd ho' (disjoint_left.1 (Xd i j fun e => hoo (congrArg some e)) ho)
  · -- composition
    rintro a b c ha hab hbc hc1 - - ⟨δ, d1, d2, d3, d4, d5⟩ ⟨δ', e1, e2, e3, e4, e5⟩
    let η : ℝ → ℂ := fun t => if t ≤ b then δ t else δ' t
    have ηl : ∀ t, t ≤ b → η t = δ t := fun t h => ite_eq_left h
    have ηr : ∀ t, b ≤ t → η t = δ' t := fun t h => by
      rcases h.eq_or_lt with rfl | h
      · rw [ηl _ le_rfl, d3, e2]
      · exact ite_eq_right (not_le.2 h)
    refine ⟨η, Continuous.if_le d1 e1 continuous_id continuous_const fun t (ht : t = b) => by rw [ht, d3, e2], by rw [ηl a hab.le, d2], by rw [ηr c hbc.le, e3], fun t ht => ?_, fun Φ O f1 f2 f3 => ?_⟩
    · rcases le_total t b with h | h
      · rw [ηl t h]; exact d4 t ⟨ht.1, h⟩
      · rw [ηr t h]; exact e4 t ⟨h, ht.2⟩
    · refine Htpy.concat hab hbc (f2 b ⟨ha.trans hab.le, hbc.le.trans hc1⟩) ?_ ?_
      · have : piece (Φ ∘ η) a b = piece (Φ ∘ δ) a b := funext fun t => congrArg Φ (ηl _ (piece_time hab.le t).2)
        rw [this]; exact d5 Φ O f1 f2 f3
      · have : piece (Φ ∘ η) b c = piece (Φ ∘ δ') b c := funext fun t => congrArg Φ (ηr _ (piece_time hbc.le t).1)
        rw [this]; exact e5 Φ O f1 f2 f3
  · intro o a b ha hab hb hEa hEb hU
    have hγI : ∀ t : 𝕀, γ (a + t * (b - a)) ∈ γ '' Icc 0 1 := fun t => ⟨_, ⟨ha.trans (piece_time hab.le t).1, (piece_time hab.le t).2.trans hb⟩, rfl⟩
    cases o with
    | none =>
      refine ⟨γ, hγ, rfl, rfl, fun t ht => ⟨hU t ht, .inl ⟨t, ⟨ha.trans ht.1, ht.2.trans hb⟩, rfl⟩⟩, fun Φ O f1 f2 _ => ?_⟩
      exact Htpy.refl (f1.comp_continuous (f := fun t : 𝕀 => γ (a + t * (b - a))) (by fun_prop) hγI) fun t _ _ => f2 _ ⟨ha.trans (piece_time hab.le t).1, (piece_time hab.le t).2.trans hb⟩
    | some i =>
      have hU' : ∀ t ∈ Icc a b, γ t ∈ X i := hU
      have ma : γ a ∈ X i \ X₁ i := ⟨hU' a ⟨le_rfl, hab.le⟩, fun h => hEa (mem_iUnion.2 ⟨i, h⟩)⟩
      have mb : γ b ∈ X i \ X₁ i := ⟨hU' b ⟨hab.le, le_rfl⟩, fun h => hEb (mem_iUnion.2 ⟨i, h⟩)⟩
      obtain ⟨p, hp⟩ := (Xp i).joinedIn _ ma _ mb
      have hd : 0 < b - a := by linarith
      let δ : ℝ → ℂ := fun t => p (projIcc 0 1 zero_le_one ((t - a) / (b - a)))
      have δc : Continuous δ := p.continuous.comp (continuous_projIcc.comp (by fun_prop))
      have δp : ∀ t : 𝕀, δ (a + t * (b - a)) = p t := fun t => by
        show p _ = p t
        congr 1
        rw [show (a + (t : ℝ) * (b - a) - a) / (b - a) = t by field_simp; ring]
        exact projIcc_val zero_le_one t
      have δa : δ a = γ a := by have := δp 0; simpa using this
      have δb : δ b = γ b := by have := δp 1; simpa using this
      refine ⟨δ, δc, δa, δb, fun t ht => ?_, fun Φ O f1 f2 f3 => ?_⟩
      · obtain ⟨s, hs⟩ := exists_time hab ht
        rw [← hs, δp]
        refine ⟨fun h => ?_, .inr ⟨i, (hp s).1⟩⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        by_cases hij : j = i
        · subst hij; exact (hp s).2 hj
        · exact disjoint_left.1 (Xd j i hij) (Xs j hj) (hp s).1
      · refine f3 i (fun t => γ (a + t * (b - a))) (fun t => δ (a + t * (b - a))) (by fun_prop) (by fun_prop) (fun t => ⟨hU' _ (piece_time hab.le t), hγI t⟩) (fun t => by rw [δp]; exact hp t) ?_ ?_
        · simp [δa]
        · simp [δb]

end

end MLC.Qc
