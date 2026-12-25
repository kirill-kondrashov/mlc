import Mlc.Research.GraphFamilyInner

/-!
# Inner pieces of depth `1` stay inner, for the star at `α`

* `Star.mem_or_neg_mem`, `Star.neg_not_mem`: `f^{-1}(Γ) = Γ ∪ -Γ`, and `Γ ∩ -Γ = ∅`.
* **`Star.touch_unique`**: in one sector of `Γ` at most one piece of depth `1` touches `Γ` (`component_unique_of_touch`).
* `exists_near_angle`: the angle of the star next to a given angle.
* **`starInner`**: so the stars are an `InnerFamily`.
* **`AlphaPair.not_touch_of_inner`**: if the piece of depth `1` of `f_{c₀}^n(c₀)` does not touch `Γ`, the same holds for `f_x^n(x)` for all `x` in the
  parameter piece `𝒫_{n+1}`.

This is the first half of section 5 of `docs/plans/yoccoz_theorem_proof.md`, step Y4 of `docs/plans/yoccoz_theorem.md`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c c₀ α y : ℂ} {a b ρ : ℝ} {p : ℕ} {E : ℕ → ℝ → ℂ}

/-- The piece of depth `1` at `v` touches the graph below the potential `ρ/2`. -/
def Touch (a : ℝ) (p : ℕ) (ρ : ℝ) (c v : ℂ) : Prop :=
  ∃ g ∈ closure (jointPiece a p ρ 1 c v), g ∈ alphaGraph a p c ∧ green_function c g < ρ / 2

namespace Star

/-! ## The preimage of the graph -/

/-- `f^{-1}(Γ) ⊆ Γ ∪ -Γ`. -/
lemma mem_or_neg_mem (h : Star c a p E α) (hp : 1 ≤ p) {v : ℂ} (hv : fc c v ∈ alphaGraph a p c) :
    v ∈ alphaGraph a p c ∨ -v ∈ alphaGraph a p c := by
  rw [h.graph_eq] at hv ⊢
  have key : ∀ w ∈ starSet E α, fc c w = fc c v → v ∈ starSet E α ∨ -v ∈ starSet E α := fun w hw e => by
    rcases fc_eq_fc_iff.1 e with rfl | rfl
    · exact Or.inl hw
    · exact Or.inr hw
  rcases hv with e | ⟨i, s, hs, e⟩
  · exact key α (Or.inl rfl) (by rw [h.fixed, e])
  · have hs' : 1 < Real.sqrt s := by rw [Real.lt_sqrt zero_le_one]; simpa using hs
    refine key (E (i + p - 1) (Real.sqrt s)) (Or.inr ⟨_, _, hs', rfl⟩) ?_
    rw [h.step _ _ hs', Real.sq_sqrt (by linarith), show i + p - 1 + 1 = i + p by omega, h.per i s hs, e]

/-- `Γ ∩ -Γ = ∅`. -/
lemma neg_not_mem (h : Star c a p E α) (hp : 1 ≤ p) {v : ℂ} (hv : v ∈ alphaGraph a p c) : -v ∉ alphaGraph a p c := by
  rw [h.graph_eq] at hv ⊢
  have hαE : ∀ i s, 1 < s → α ≠ -E i s := fun i s hs e => by
    have h1 := h.green i hs
    have h2 := PuzzleBase.green_fc (c := c) (-E i s)
    rw [fc_neg, PuzzleBase.green_fc, ← e, h.green_alpha, h1] at h2
    linarith [Real.log_pos hs]
  rintro (e' | ⟨j, t, ht, e'⟩) <;> rcases hv with e | ⟨i, s, hs, e⟩
  · rw [e] at e'; exact h.alpha_ne (self_eq_neg.1 e'.symm)
  · rw [e] at e'; exact hαE i s hs e'.symm
  · rw [e] at e'; exact hαE j t ht (by rw [← e', neg_neg])
  · rw [e] at e'
    -- the two rays have one image
    have hG : Real.log s = Real.log t := by
      have h1 := PuzzleBase.green_fc (c := c) (-E i s)
      rw [fc_neg, PuzzleBase.green_fc, h.green i hs, e', h.green j ht] at h1
      linarith
    have hst := Real.log_injOn_pos (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) hG
    subst hst
    have h2 : E (i + 1) (s ^ 2) = E (j + 1) (s ^ 2) := by rw [← h.step i s hs, ← h.step j s hs, ← e', fc_neg]
    obtain ⟨n, hn⟩ := exists_pow_gt (one_lt_pow₀ hs two_ne_zero) (eG c)
    -- the angles agree after `n + 1` steps, so they agree
    have h3 : ∀ m, n ≤ m → ∃ k : ℤ, (2 : ℝ) ^ (i + 1 + m) * a = 2 ^ (j + 1 + m) * a + k := fun m hm => by
      have hm' : eG c < (s ^ 2) ^ 2 ^ m := hn.trans_le (pow_le_pow_right₀ (one_lt_pow₀ hs two_ne_zero).le (Nat.pow_le_pow_right two_pos hm))
      have h4 := congrArg ((fc c)^[m]) h2
      rw [h.iterate _ _ (one_lt_pow₀ hs two_ne_zero), h.iterate _ _ (one_lt_pow₀ hs two_ne_zero), h.eq _ _ hm', h.eq _ _ hm'] at h4
      exact (dynRay_eq hm' hm' h4).2
    have h5 : ∀ t, eG c < t → E i t = E j t := fun t ht => by
      have ht1 := (one_le_eG c).trans_lt ht
      obtain ⟨M, hM1, hM2⟩ : ∃ M, n ≤ M ∧ ∃ k, 1 + M = p * k := ⟨p * (n + 1) - 1, by have := Nat.le_mul_of_pos_left (n + 1) hp; omega, n + 1, by
        have := Nat.le_mul_of_pos_left (n + 1) hp; omega⟩
      obtain ⟨k, hk⟩ := hM2
      have hper : ∀ l q, E (l + p * q) t = E l t := fun l q => by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, ← add_assoc, h.per _ _ ht1, ih]
      obtain ⟨l, hl⟩ := h3 M hM1
      rw [← hper i k, ← hper j k, ← hk, h.eq _ _ ht, h.eq _ _ ht, ← add_assoc, ← add_assoc, hl]
      exact dynRay_add_int c _ _ ((eG_pos c).trans ht)
    -- two stars with the same angles
    have hshift : ∀ l, Star c (2 ^ l * a) p (fun m => E (l + m)) α := fun l =>
      ⟨fun m => h.cont _, fun m => h.lands _, fun m t ht => by show E (l + m) t = _; rw [h.eq _ _ ht, pow_add, mul_comm ((2 : ℝ) ^ l), mul_assoc],
        fun m t ht => h.step _ t ht, fun m t ht => by show E (l + (m + p)) t = _; rw [← add_assoc]; exact h.per _ t ht, fun m t ht => h.ne _ t ht, h.rep⟩
    have hs1 := hshift i
    have hs2 : Star c (2 ^ i * a) p (fun m => E (j + m)) α := by
      refine ⟨(hshift j).cont, (hshift j).lands, fun m t ht => ?_, (hshift j).step, (hshift j).per, (hshift j).ne, h.rep⟩
      rw [← hs1.eq m t ht]
      -- `E_{j+m} = E_{i+m}` above the critical level
      show E (j + m) t = E (i + m) t
      have ht1 := (one_le_eG c).trans_lt ht
      have h7 : ∀ m t, eG c < t → E (i + m) t = E (j + m) t := by
        intro m
        induction m with
        | zero => exact fun t ht => h5 t ht
        | succ m ih =>
          intro t ht
          have ht0 : 0 < t := (eG_pos c).trans ht
          obtain ⟨k, hk⟩ : ∃ k : ℤ, (2 : ℝ) ^ (i + m) * a = 2 ^ (j + m) * a + k := by
            have := ih t ht
            rw [h.eq _ _ ht, h.eq _ _ ht] at this
            exact (dynRay_eq ht ht this).2
          rw [h.eq _ _ ht, h.eq _ _ ht, show i + (m + 1) = i + m + 1 by omega, show j + (m + 1) = j + m + 1 by omega, pow_succ', pow_succ', mul_assoc,
            mul_assoc, hk, mul_add, show (2 : ℝ) * (k : ℝ) = ((2 * k : ℤ) : ℝ) by push_cast; ring]
          exact dynRay_add_int c _ _ ht0
      exact (h7 m t ht).symm
    have h8 := (hs1.unique hs2).2 0 s hs
    simp only [add_zero] at h8
    rw [← h8] at e'
    exact h.ne i s hs (self_eq_neg.1 e'.symm)

/-- The domain of depth `1` is `{G < ρ/2}` without `Γ` and `-Γ`. -/
lemma domain_one_eq (h : Star c a p E α) (hp : 1 ≤ p) :
    {z | (c, z) ∈ jointDom a p ρ 1} = {z | green_function c z < ρ / 2 ∧ z ∉ alphaGraph a p c ∧ z ∉ {z | -z ∈ alphaGraph a p c}} := by
  ext v
  exact mem_famDom_one_iff (Γ := alphaGraph a p) (by rw [h.graph_eq]; exact h.inv_starSet) fun v => h.mem_or_neg_mem hp

/-! ## One touching piece in each sector -/

/-- **At most one piece of depth `1` in a sector touches the graph.** -/
theorem touch_unique (h : Star c a p E α) (hp : 1 ≤ p) (hρ : 0 < ρ) (hG : green_function c 0 < ρ / 2) {v q : ℂ} (hv : Touch a p ρ c v)
    (hq : Touch a p ρ c q) (hs : q ∈ (h.base hp (half_pos hρ)).piece 0 v) : q ∈ jointPiece a p ρ 1 c v := by
  have hcl : IsClosed (alphaGraph a p c) := by rw [h.graph_eq]; exact h.isClosed_starSet hp
  have hΓc : IsPreconnected (alphaGraph a p c ∩ {z | green_function c z < ρ / 2}) := by
    refine isPreconnected_of_forall α fun z hz => ?_
    have hαG : α ∈ alphaGraph a p c ∩ {z | green_function c z < ρ / 2} := ⟨by rw [h.graph_eq]; exact Or.inl rfl, by
      show green_function c α < ρ / 2; rw [h.green_alpha]; linarith⟩
    have hz1 := hz.1
    rw [h.graph_eq] at hz1
    rcases hz1 with rfl | ⟨i, s, hs, rfl⟩
    · exact ⟨{z}, singleton_subset_iff.2 hαG, rfl, rfl, isPreconnected_singleton⟩
    refine ⟨closeAt (E i) α '' Icc 1 s, ?_, ⟨1, ⟨le_rfl, hs.le⟩, by simp [closeAt]⟩, ⟨s, ⟨hs.le, le_rfl⟩, closeAt_of_ne hs.ne'⟩,
      isPreconnected_Icc.image _ ((continuousOn_closeAt (h.cont i) (h.lands i)).mono Icc_subset_Ici_self)⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with e | ht1
    · rw [← e, show closeAt (E i) α 1 = α by simp [closeAt]]; exact hαG
    · rw [closeAt_of_ne ht1.ne', h.graph_eq]
      refine ⟨Or.inr ⟨i, t, ht1, rfl⟩, ?_⟩
      have h1 : green_function c (E i s) < ρ / 2 := hz.2
      show green_function c (E i t) < ρ / 2
      rw [h.green i hs] at h1
      rw [h.green i ht1]
      exact (Real.log_le_log (by linarith) ht.2).trans_lt h1
  unfold Touch jointPiece at hv hq
  unfold jointPiece
  rw [h.domain_one_eq hp] at hv hq ⊢
  refine component_unique_of_touch hρ hG hcl (hcl.preimage continuous_neg) (fun z hz => h.neg_not_mem hp hz) hΓc hv hq ?_
  have hs : q ∈ connectedComponentIn ((h.base hp (half_pos hρ)).domain 0) v := hs
  rwa [PuzzleBase.domain_zero] at hs

end Star

/-! ## The angles next to the star -/

/-- The angles of the star are finitely many in a bounded interval. -/
lemma finite_starAngle {m : ℤ} (hp : 1 ≤ p) (hm : (2 : ℝ) ^ p * a = a + m) (x z : ℝ) : {φ | StarAngle a φ ∧ x ≤ φ ∧ φ ≤ z}.Finite := by
  have hred : ∀ i : ℕ, ∃ j < p, ∃ k : ℤ, (2 : ℝ) ^ i * a = 2 ^ j * a + k := by
    intro i
    induction i with
    | zero => exact ⟨0, hp, 0, by simp⟩
    | succ i ih =>
      obtain ⟨j, hj, k, hk⟩ := ih
      by_cases h1 : j + 1 < p
      · exact ⟨j + 1, h1, 2 * k, by rw [pow_succ', mul_assoc, hk, pow_succ']; push_cast; ring⟩
      · obtain rfl : p = j + 1 := by omega
        refine ⟨0, hp, m + 2 * k, ?_⟩
        rw [pow_succ', mul_assoc, hk]
        rw [pow_succ', mul_assoc] at hm
        push_cast; linear_combination hm
  refine ((Finset.range p).finite_toSet.biUnion (t := fun j => (fun k : ℤ => (2 : ℝ) ^ j * a + k) '' Icc ⌈x - 2 ^ j * a⌉ ⌊z - 2 ^ j * a⌋)
    fun j _ => (finite_Icc _ _).image _).subset ?_
  rintro φ ⟨⟨i, k, rfl⟩, h1, h2⟩
  obtain ⟨j, hj, l, hl⟩ := hred i
  refine mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hj)) ⟨l + k, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith

/-- An angle next to the star, in the sector of `θ`. -/
lemma exists_near_angle {m : ℤ} (hp : 1 ≤ p) (hm : (2 : ℝ) ^ p * a = a + m) {θ : ℝ} (hθ : ¬ StarAngle a θ) :
    ∃ θ₀ η, StarAngle a θ₀ ∧ θ₀ < η ∧ η ≤ θ ∧ (∀ x, θ₀ < x → x ≤ θ → ¬ StarAngle a x) ∧ ∀ x, θ₀ < x → x ≤ η → ¬ StarAngle a (2 * x) :=
  exists_near_angle_of_finite (finite_starAngle hp hm) (finite_starAngle hp hm) (fun _ h k => h.add_int k) ⟨a, 0, 0, by simp⟩ hθ

/-- **The stars are an inner family.** -/
theorem starInner {m : ℤ} (hp : 1 ≤ p) (hm : (2 : ℝ) ^ p * a = a + m) :
    InnerFamily {c | ∃ E α, Star c a p E α} (alphaGraph a p) (StarAngle a) where
  toGraphFamily := starFamily a hp
  sat := fun _ hc _ hg => (starFamily a hp).sat_of_odd (fun _ ⟨_, _, h⟩ _ hv => h.mem_or_neg_mem hp hv)
    (fun _ ⟨_, _, h⟩ _ hv => h.neg_not_mem hp hv) hc hg
  lower := fun c ⟨_, _, h⟩ g hg δ hδ => by
    rw [h.graph_eq] at hg
    rcases hg with rfl | ⟨i, s, hs, rfl⟩
    · filter_upwards [h.stable hp hδ 1] with x hx
      obtain ⟨E', α', h', q1, -⟩ := hx
      exact ⟨α', by rw [h'.graph_eq]; exact Or.inl rfl, by rwa [dist_eq_norm]⟩
    · filter_upwards [h.stable hp hδ s] with x hx
      obtain ⟨E', α', h', -, q2⟩ := hx
      exact ⟨E' i s, by rw [h'.graph_eq]; exact Or.inr ⟨i, s, hs, rfl⟩, by rw [dist_eq_norm]; exact q2 i s hs le_rfl⟩
  near := fun c hc ρ hρ hG θ s hθ hs hsρ ht => by
    obtain ⟨_, _, h⟩ := hc
    have hθ' : ¬ StarAngle a θ := by
      rintro ⟨i, k, rfl⟩
      exact hθ ⟨i + 1, 2 * k, by push_cast; ring⟩
    obtain ⟨θ₀, η, a0, a1, a2, a3, a4⟩ := exists_near_angle hp hm hθ'
    have ht' : Touch a p ρ c (dynRay c η s) := by
      exact (starFamily a hp).touch_of_near ⟨_, _, h⟩ a0 a1 a4 hs hsρ
    refine ⟨θ₀, η, a0, a1, a4, h.touch_unique hp hρ hG ht ht' ?_⟩
    refine h.sector_piece hp (half_pos hρ) (fun z hz => ?_) hs hsρ hs hsρ
    rw [uIcc_of_ge a2] at hz
    exact a3 z (a1.trans_le hz.1) hz.2

/-- **The stars over the wake of a pair are an inner family.** -/
theorem AlphaPair.innerFamily (H : AlphaPair a b p y) (hstar : ∀ c ∈ wake a b y, ∃ E α, Star c a p E α) :
    InnerFamily (wake a b y) (alphaGraph a p) (StarAngle a) :=
  have ⟨_, hm⟩ := H.per
  (starInner H.pair.hp hm).mono (isOpen_wake H.land₁ H.land₂) hstar

/-- **An inner piece stays inner over the parameter piece.** -/
theorem AlphaPair.not_touch_of_inner (H : AlphaPair a b p y) (hstar : ∀ c ∈ wake a b y, ∃ E α, Star c a p E α) (hρ : 0 < ρ)
    (hc₀ : c₀ ∈ MandelbrotSet) {n : ℕ} (h0 : ¬ Touch a p ρ c₀ (critF n c₀)) {x : ℂ} (hx : x ∈ paraPiece a p ρ (wake a b y) (n + 1) c₀) :
    ¬ Touch a p ρ x (critF n x) := (H.innerFamily hstar).not_touch_of_not_touch hρ hc₀ h0 hx

end

end MLC.Quadratic
