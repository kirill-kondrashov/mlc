import MlcUnconditional.CrossingArcs
import MlcUnconditional.OrthoArcs
import MlcUnconditional.InverseBranches
import MlcUnconditional.PathLift

/-!
# The second step of the alignment: arcs that cross a lifted arc have a piece that crosses the arc

For stage 7 of `docs/plans/bounded_satellites.md`. The statement is the core of Lemma 5.3 of J. Kahn, [math/0609045](https://arxiv.org/abs/math/0609045), and of 6.3 of the notes of Kurik (**[K]**, `AL-proof.md`); the proof is another one, without homotopies. No code of Kurik, no result of Jaswal.

An arc `v` joins two points `τ`, `o` of the line in the half plane, `g` is an inverse branch of `f`, and `E = g v ∪ X` is the lifted arc, prolonged outside the range of `g` to an arc from `τ'` to `o'`. A path `σ` from `s` to `s'` is cut into pieces by the set `Z` over `f⁻¹ C`.

* `Joined E p q`: `p` and `q` are in a connected set off `E`; `not_joined_of_links`: linked ends are not joined.
* `exists_piece`: if the ends of `σ` are not joined off `E`, then some piece has ends that are not joined.
* `arc_avoids`: two points of the half plane near `u` and `u'` are joined by an arc of a circle that avoids all geodesics whose ends are not linked with `u`, `u'`.
* **`exists_linked_piece`**: if `s, s'` are linked with `τ', o'`, then `σ` has a piece whose image under `f` lifts to a path with ends that are linked with the ends of a translate of `v`.
* `IsChain`: a path that is a chain of lifts of arcs of a system `R`; **`IsChain.not_links`**: if the system is not linked with `v`, the chain is not linked with the lift of `v`.
-/

open Set Metric Filter Topology Complex
open scoped ComplexConjugate

namespace MLC.Waves

noncomputable section

/-- `p` and `q` are in a connected set of the closed half plane off `E`. -/
def Joined (E : Set ℂ) (p q : ℂ) : Prop := ∃ B : Set ℂ, IsPreconnected B ∧ (∀ z ∈ B, 0 ≤ z.im) ∧ Disjoint B E ∧ p ∈ B ∧ q ∈ B

variable {E : Set ℂ} {p q r : ℂ}

lemma Joined.symm (h : Joined E p q) : Joined E q p := by obtain ⟨B, h1, h2, h3, h4, h5⟩ := h; exact ⟨B, h1, h2, h3, h5, h4⟩

lemma Joined.trans (h : Joined E p q) (h' : Joined E q r) : Joined E p r := by
  obtain ⟨B, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨B', h1', h2', h3', h4', h5'⟩ := h'
  exact ⟨B ∪ B', h1.union q h5 h4' h1', fun z hz => hz.elim (h2 z) (h2' z), h3.union_left h3', .inl h4, .inr h5'⟩

/-- **Linked ends are not joined.** -/
theorem not_joined_of_links (hE : IsClosed E) (hEc : IsPreconnected E) (hEu : ∀ z ∈ E, 0 ≤ z.im) {s s' t o : ℝ} (ht : (t : ℂ) ∈ E) (ho : (o : ℂ) ∈ E) (h : Links s s' t o) : ¬ Joined E s s' := by
  -- in one order
  have key : ∀ {E : Set ℂ}, IsClosed E → IsPreconnected E → (∀ z ∈ E, 0 ≤ z.im) → ∀ {s s' t o : ℝ}, (t : ℂ) ∈ E → (o : ℂ) ∈ E → t < s → s < o → o < s' → ¬ Joined E s s' := by
    rintro E hE hEc hEu s s' t o ht ho h1 h2 h3 ⟨B, b1, b2, b3, b4, b5⟩
    exact Plane.not_linked hE hEc b1 hEu b2 b3.symm ht ho b4 b5 h1 h2 h3
  -- the mirror image
  have key' : ∀ {s s' t o : ℝ}, (t : ℂ) ∈ E → (o : ℂ) ∈ E → s < t → t < s' → s' < o → ¬ Joined E s s' := by
    rintro s s' t o ht ho h1 h2 h3 ⟨B, b1, b2, b3, b4, b5⟩
    set R : ℂ → ℂ := fun z => -conj z with hR
    have hRc : Continuous R := (continuous_conj).neg
    have hRR : ∀ z, R (R z) = z := fun z => by simp [hR]
    have hRr : ∀ x : ℝ, R x = ((-x : ℝ) : ℂ) := fun x => by simp [hR]
    have hRi : ∀ z, (R z).im = z.im := fun z => by simp [hR]
    have hpre : ∀ S : Set ℂ, R '' S = R ⁻¹' S := fun S => by
      ext z; exact ⟨by rintro ⟨w, hw, rfl⟩; rw [mem_preimage, hRR]; exact hw, fun hz => ⟨R z, hz, hRR z⟩⟩
    refine key (E := R '' E) (by rw [hpre]; exact hE.preimage hRc) (hEc.image _ hRc.continuousOn) (by rintro _ ⟨z, hz, rfl⟩; rw [hRi]; exact hEu z hz) (s := -s') (s' := -s) (t := -o) (o := -t)
      ⟨o, ho, hRr o⟩ ⟨t, ht, hRr t⟩ (by linarith) (by linarith) (by linarith) ⟨R '' B, b1.image _ hRc.continuousOn, by rintro _ ⟨z, hz, rfl⟩; rw [hRi]; exact b2 z hz, ?_, ⟨s', b5, hRr s'⟩, ⟨s, b4, hRr s⟩⟩
    rw [hpre, hpre]; exact b3.preimage R
  have hss : s ≠ s' := by rintro rfl; rw [Links] at h; nlinarith [mul_self_nonneg ((s - t) * (s - o))]
  have hto : t ≠ o := by rintro rfl; rw [Links] at h; nlinarith [mul_self_nonneg ((s - t) * (s' - t))]
  rcases lt_or_gt_of_ne hss with h1 | h1 <;> rcases lt_or_gt_of_ne hto with h2 | h2
  · rcases h.lt_or h1 h2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
    exacts [key' ht ho a b c, key hE hEc hEu ht ho a b c]
  · rcases h.swap'.lt_or h1 h2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
    exacts [key' ho ht a b c, key hE hEc hEu ho ht a b c]
  · rcases h.swap.lt_or h1 h2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
    exacts [fun hj => key' ht ho a b c hj.symm, fun hj => key hE hEc hEu ht ho a b c hj.symm]
  · rcases h.swap.swap'.lt_or h1 h2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
    exacts [fun hj => key' ho ht a b c hj.symm, fun hj => key hE hEc hEu ho ht a b c hj.symm]

/-- **A piece with ends that are not joined.** -/
theorem exists_piece (hE : IsClosed E) {Z : Set ℂ} (hZ : IsClosed (Z ∪ {z | z.im ≤ 0})) (hZE : Disjoint Z E) {σ : ℝ → ℂ} (hσ : ContinuousOn σ (Icc 0 1)) (hσu : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (σ t).im) (h0i : 0 ≤ (σ 0).im) (h1i : 0 ≤ (σ 1).im) (h0 : σ 0 ∉ E) (h1 : σ 1 ∉ E)
    (hnj : ¬ Joined E (σ 0) (σ 1)) :
    ∃ t₀ t₁ : ℝ, 0 ≤ t₀ ∧ t₀ < t₁ ∧ t₁ ≤ 1 ∧ (t₀ = 0 ∨ σ t₀ ∈ Z) ∧ (t₁ = 1 ∨ σ t₁ ∈ Z) ∧ (∀ t ∈ Ioo t₀ t₁, σ t ∉ Z) ∧ σ t₀ ∉ E ∧ σ t₁ ∉ E ∧ ¬ Joined E (σ t₀) (σ t₁) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσi : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (σ t).im := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; exact h0i
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h']; exact h1i
    · exact (hσu t ⟨h, h'⟩).le
  -- the times in question
  set T : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ (t = 0 ∨ t = 1 ∨ σ t ∈ Z)} with hT
  have hTE : ∀ t ∈ T, σ t ∉ E := by
    rintro t ⟨-, rfl | rfl | h⟩
    exacts [h0, h1, disjoint_left.1 hZE h]
  have hTc : IsClosed T := by
    have e : T = {t | t ∈ Icc (0 : ℝ) 1 ∧ σ t ∈ Z ∪ {z | z.im ≤ 0}} ∪ {0, 1} := by
      ext t; constructor
      · rintro ⟨ht, rfl | rfl | h⟩
        exacts [.inr (.inl rfl), .inr (.inr rfl), .inl ⟨ht, .inl h⟩]
      · rintro (⟨ht, h | h⟩ | rfl | rfl)
        · exact ⟨ht, .inr (.inr h)⟩
        · refine ⟨ht, ?_⟩
          by_contra hno
          push Not at hno
          have h2 : (σ t).im ≤ 0 := h
          linarith [hσu t ⟨lt_of_le_of_ne ht.1 (Ne.symm hno.1), lt_of_le_of_ne ht.2 hno.2.1⟩]
        · exact ⟨h01, .inl rfl⟩
        · exact ⟨h11, .inr (.inl rfl)⟩
    rw [e]
    exact (hσ.preimage_isClosed_of_isClosed isClosed_Icc hZ).union (toFinite _).isClosed
  -- near a time in `T` everything is joined
  have hloc : ∀ t ∈ T, ∃ δ > 0, ∀ t' ∈ Icc (0 : ℝ) 1, |t' - t| < δ → Joined E (σ t) (σ t') := by
    intro t ht
    have h2 : ∀ᶠ t' in 𝓝[Icc 0 1] t, σ t' ∉ E := (hσ t ht.1).eventually (hE.isOpen_compl.mem_nhds (hTE t ht))
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
    refine ⟨δ, hδ, fun t' ht' hd => ⟨σ '' uIcc t t', ?_, ?_, disjoint_left.2 ?_, ⟨t, left_mem_uIcc, rfl⟩, ⟨t', right_mem_uIcc, rfl⟩⟩⟩
    · exact isPreconnected_uIcc.image _ (hσ.mono (uIcc_subset_Icc ht.1 ht'))
    · rintro _ ⟨r, hr, rfl⟩; exact hσi r (uIcc_subset_Icc ht.1 ht' hr)
    · rintro _ ⟨r, hr, rfl⟩
      refine h3 ⟨?_, uIcc_subset_Icc ht.1 ht' hr⟩
      rw [mem_ball, Real.dist_eq]
      exact (abs_sub_left_of_mem_uIcc hr).trans_lt hd
  -- the last time that is joined with the start
  set J : Set ℝ := {t | t ∈ T ∧ Joined E (σ 0) (σ t)} with hJ
  have h0T : (0 : ℝ) ∈ T := ⟨h01, .inl rfl⟩
  have h1T : (1 : ℝ) ∈ T := ⟨h11, .inr (.inl rfl)⟩
  have h0J : (0 : ℝ) ∈ J := by
    obtain ⟨δ, hδ, h2⟩ := hloc 0 h0T
    exact ⟨h0T, h2 0 h01 (by simpa using hδ)⟩
  have hJc : IsClosed J := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have htT : t ∈ T := closure_minimal (fun x (hx : x ∈ J) => hx.1) hTc ht
    obtain ⟨δ, hδ, h2⟩ := hloc t htT
    obtain ⟨t', ht', hd⟩ := Metric.mem_closure_iff.1 ht δ hδ
    refine ⟨htT, ht'.2.trans (h2 t' ht'.1.1 ?_).symm⟩
    rw [dist_comm, Real.dist_eq] at hd; exact hd
  have hJb : BddAbove J := ⟨1, fun t ht => ht.1.1.2⟩
  set t₀ := sSup J with ht₀
  have ht₀J : t₀ ∈ J := hJc.csSup_mem ⟨0, h0J⟩ hJb
  have hlast : ∀ t ∈ T, t₀ < t → ¬ Joined E (σ 0) (σ t) := fun t ht hlt hj => absurd (le_csSup hJb ⟨ht, hj⟩) (not_le.2 hlt)
  have ht₀1 : t₀ < 1 := lt_of_le_of_ne ht₀J.1.1.2 fun e => hnj (e ▸ ht₀J.2)
  -- the next time
  obtain ⟨δ, hδ, h2⟩ := hloc t₀ ht₀J.1
  set N : Set ℝ := T ∩ Ici (t₀ + δ) with hN
  have hafter : ∀ t ∈ T, t₀ < t → t ∈ N := fun t ht hlt => by
    refine ⟨ht, ?_⟩
    by_contra hlt'
    have h3 : t < t₀ + δ := not_le.1 hlt'
    exact hlast t ht hlt (ht₀J.2.trans (h2 t ht.1 (by rw [abs_of_pos (by linarith)]; linarith)))
  have hNc : IsClosed N := hTc.inter isClosed_Ici
  have hNb : BddBelow N := ⟨t₀ + δ, fun t ht => ht.2⟩
  have h1N := hafter 1 h1T ht₀1
  set t₁ := sInf N with ht₁
  have ht₁N : t₁ ∈ N := hNc.csInf_mem ⟨1, h1N⟩ hNb
  have hlt : t₀ < t₁ := by have : t₀ + δ ≤ t₁ := ht₁N.2; linarith
  refine ⟨t₀, t₁, ht₀J.1.1.1, hlt, ht₁N.1.1.2, ?_, ?_, fun t ht hz => ?_, hTE _ ht₀J.1, hTE _ ht₁N.1, fun hj => hlast t₁ ht₁N.1 hlt (ht₀J.2.trans hj)⟩
  · rcases ht₀J.1.2 with h | h | h
    exacts [.inl h, absurd h ht₀1.ne, .inr h]
  · rcases ht₁N.1.2 with h | h | h
    exacts [absurd h (ht₀J.1.1.1.trans_lt hlt).ne', .inl h, .inr h]
  · have htT : t ∈ T := ⟨⟨ht₀J.1.1.1.trans ht.1.le, ht.2.le.trans ht₁N.1.1.2⟩, .inr (.inr hz)⟩
    exact absurd (csInf_le hNb (hafter t htT ht.1)) (not_le.2 ht.2)

/-! ### Geodesics that are not linked with two points -/

/-- The sign tells the side of the geodesic from `y` to `y'`. -/
def side (y y' : ℝ) (z : ℂ) : ℝ := (z.re - y) * (z.re - y') + z.im ^ 2

/-- Near a point of the line away from `y`, `y'` the side is that of the point. -/
lemma side_near {u ε y y' : ℝ} (hy : ε ≤ |y - u|) (hy' : ε ≤ |y' - u|) {z : ℂ} (hz : ‖z - u‖ < ε) : 0 < side y y' z * ((u - y) * (u - y')) := by
  have hε : 0 < ε := (norm_nonneg _).trans_lt hz
  have h1 : (z.re - u) ^ 2 + z.im ^ 2 < ε ^ 2 := by
    have h2 := pow_lt_pow_left₀ hz (norm_nonneg _) two_ne_zero
    rw [← normSq_eq_norm_sq, normSq_apply] at h2
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h2
    linarith
  set x := z.re - u with hx
  set a := u - y with ha
  set b := u - y' with hb
  have hxε : |x| < ε := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg z.im]) hε.le
  obtain ⟨x1, x2⟩ := abs_lt.1 hxε
  have e : side y y' z = (a + x) * (b + x) + z.im ^ 2 := by rw [side, ha, hb, hx]; ring
  have ha' : a ≤ -ε ∨ ε ≤ a := by
    rcases le_abs.1 hy with h | h
    · left; linarith
    · right; linarith
  have hb' : b ≤ -ε ∨ ε ≤ b := by
    rcases le_abs.1 hy' with h | h
    · left; linarith
    · right; linarith
  rw [e]
  rcases ha' with h2 | h2 <;> rcases hb' with h3 | h3
  · have h4 : 0 < (a + x) * (b + x) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    exact mul_pos (by positivity) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  · have h4 : (ε - x) * (ε + x) ≤ -(a + x) * (b + x) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    exact mul_pos_of_neg_of_neg (by nlinarith) (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  · have h4 : (ε + x) * (ε - x) ≤ (a + x) * -(b + x) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    exact mul_pos_of_neg_of_neg (by nlinarith) (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  · have h4 : 0 < (a + x) * (b + x) := mul_pos (by linarith) (by linarith)
    exact mul_pos (by positivity) (mul_pos (by linarith) (by linarith))

/-- **Two points on the same side of many geodesics** are joined by an arc that avoids them all. -/
theorem arc_avoids {p q : ℂ} (hp : 0 < p.im) (hq : 0 < q.im) : ∃ A : Set ℂ, IsPreconnected A ∧ A ⊆ upper ∧ p ∈ A ∧ q ∈ A ∧ ∀ y y' : ℝ, 0 < side y y' p * side y y' q → Disjoint A (geod y y') := by
  set R : ℝ → ℝ := fun k => (1 - k) * p.re + k * q.re with hR
  set N : ℝ → ℝ := fun k => (1 - k) * (p.re ^ 2 + p.im ^ 2) + k * (q.re ^ 2 + q.im ^ 2) with hN
  have hpos : ∀ k ∈ Icc (0 : ℝ) 1, 0 < N k - R k ^ 2 := by
    rintro k ⟨h0, h1⟩
    have e : N k - R k ^ 2 = k * (1 - k) * (p.re - q.re) ^ 2 + ((1 - k) * p.im ^ 2 + k * q.im ^ 2) := by simp only [hR, hN]; ring
    have h2 : 0 ≤ k * (1 - k) * (p.re - q.re) ^ 2 := mul_nonneg (mul_nonneg h0 (by linarith)) (sq_nonneg _)
    have h3 : 0 < (1 - k) * p.im ^ 2 + k * q.im ^ 2 := by
      rcases eq_or_lt_of_le h0 with h | h
      · rw [← h]; simpa using pow_pos hp 2
      · have := mul_pos h (pow_pos hq 2)
        have := mul_nonneg (by linarith : 0 ≤ 1 - k) (sq_nonneg p.im)
        linarith
    rw [e]; linarith
  set γ : ℝ → ℂ := fun k => ⟨R k, √(N k - R k ^ 2)⟩ with hγ
  have hγc : Continuous γ := by
    have h1 : Continuous R := by fun_prop
    have h2 : Continuous fun k => √(N k - R k ^ 2) := by fun_prop
    have e : γ = fun k => ((R k : ℝ) : ℂ) + ((√(N k - R k ^ 2) : ℝ) : ℂ) * I := funext fun k => Complex.ext (by simp [hγ]) (by simp [hγ])
    rw [e]; fun_prop
  refine ⟨γ '' Icc 0 1, isPreconnected_Icc.image _ hγc.continuousOn, ?_, ⟨0, by simp, ?_⟩, ⟨1, by simp, ?_⟩, fun y y' h => disjoint_left.2 ?_⟩
  · rintro _ ⟨k, hk, rfl⟩; exact Real.sqrt_pos.2 (hpos k hk)
  · refine Complex.ext (by simp [hγ, hR]) ?_
    simp only [hγ, hR, hN]; norm_num; exact Real.sqrt_sq hp.le
  · refine Complex.ext (by simp [hγ, hR]) ?_
    simp only [hγ, hR, hN]; norm_num; exact Real.sqrt_sq hq.le
  · rintro _ ⟨k, hk, rfl⟩ ⟨-, h0⟩
    -- the side is an affine function along the arc
    have e : side y y' (γ k) = (1 - k) * side y y' p + k * side y y' q := by
      have h1 : (γ k).im ^ 2 = N k - R k ^ 2 := Real.sq_sqrt (hpos k hk).le
      have h2 : (γ k).re = R k := rfl
      rw [side, h1, h2, side, side]; simp only [hR, hN]; ring
    have h1 : side y y' (γ k) = 0 := h0
    rw [e] at h1
    have h2 : 0 < side y y' p ^ 2 := by have : side y y' p ≠ 0 := left_ne_zero_of_mul h.ne'; positivity
    have h3 : 0 < side y y' q ^ 2 := by have : side y y' q ≠ 0 := right_ne_zero_of_mul h.ne'; positivity
    have h4 : 0 ≤ 1 - k := by linarith [hk.2]
    have h5 : (1 - k) * side y y' p ^ 2 + k * (side y y' p * side y y' q) = 0 := by linear_combination side y y' p * h1
    have h6 : (1 - k) * (side y y' p * side y y' q) + k * side y y' q ^ 2 = 0 := by linear_combination side y y' q * h1
    have h7 := mul_nonneg h4 h2.le
    have h8 := mul_nonneg hk.1 h.le
    have h9 := mul_nonneg h4 h.le
    have h10 := mul_nonneg hk.1 h3.le
    have h11 : (1 - k) = 0 := (mul_eq_zero.1 (by linarith : (1 - k) * side y y' p ^ 2 = 0)).resolve_right h2.ne'
    have h12 : k = 0 := (mul_eq_zero.1 (by linarith : k * side y y' q ^ 2 = 0)).resolve_right h3.ne'
    linarith

/-- Two real points that are not linked with the ends of a geodesic. -/
lemma side_mul_pos {u u' ε y y' : ℝ} (hε : 0 < ε) (h1 : ε ≤ |y - u|) (h2 : ε ≤ |y' - u|) (h3 : ε ≤ |y - u'|) (h4 : ε ≤ |y' - u'|) (hl : ¬ Links u u' y y') {p q : ℂ} (hp : ‖p - u‖ < ε) (hq : ‖q - u'‖ < ε) : 0 < side y y' p * side y y' q := by
  have a := side_near h1 h2 hp
  have b := side_near h3 h4 hq
  have hne : ∀ {s t : ℝ}, ε ≤ |s - t| → t - s ≠ 0 := fun {s t} h h0 => by
    have : s - t = 0 := by linarith
    rw [this, abs_zero] at h; linarith
  have c : 0 < ((u - y) * (u - y')) * ((u' - y) * (u' - y')) := by
    refine lt_of_le_of_ne ?_ (mul_ne_zero (mul_ne_zero (hne h1) (hne h2)) (mul_ne_zero (hne h3) (hne h4))).symm
    rw [Links] at hl
    linarith [show (u - y) * (u' - y') * ((u - y') * (u' - y)) = ((u - y) * (u - y')) * ((u' - y) * (u' - y')) by ring]
  have d := mul_pos a b
  by_contra hno
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hno) c.le
  linarith [show side y y' p * ((u - y) * (u - y')) * (side y y' q * ((u' - y) * (u' - y'))) = side y y' p * side y y' q * (((u - y) * (u - y')) * ((u' - y) * (u' - y'))) by ring]

/-! ### The step -/

/-- **Uniqueness of lifted paths.** -/
lemma path_unique {F : ℂ → ℂ} {t₀ t₁ : ℝ} {a b : ℝ → ℂ} (ha : ContinuousOn a (Ioo t₀ t₁)) (hb : ContinuousOn b (Ioo t₀ t₁)) (hF : ∀ t ∈ Ioo t₀ t₁, ∃ O ∈ 𝓝 (a t), InjOn F O) (h : ∀ t ∈ Ioo t₀ t₁, F (a t) = F (b t)) {t : ℝ} (ht : t ∈ Ioo t₀ t₁) (e : a t = b t) : ∀ r ∈ Ioo t₀ t₁, a r = b r := by
  have hI : IsOpen (Ioo t₀ t₁) := isOpen_Ioo
  have hU : IsOpen {r | r ∈ Ioo t₀ t₁ ∧ a r = b r} := by
    refine isOpen_iff_mem_nhds.2 fun r ⟨hr, er⟩ => ?_
    obtain ⟨O, hO, hi⟩ := hF r hr
    filter_upwards [hI.mem_nhds hr, (ha.continuousAt (hI.mem_nhds hr)).eventually hO, (hb.continuousAt (hI.mem_nhds hr)).eventually (er ▸ hO)] with x h1 h2 h3
    exact ⟨h1, hi h2 h3 (h x h1)⟩
  have hV : IsOpen {r | r ∈ Ioo t₀ t₁ ∧ a r ≠ b r} := by
    refine isOpen_iff_mem_nhds.2 fun r ⟨hr, er⟩ => ?_
    filter_upwards [hI.mem_nhds hr, (((ha.sub hb).continuousAt (hI.mem_nhds hr))).eventually_ne (sub_ne_zero.2 er)] with x h1 h2
    exact ⟨h1, sub_ne_zero.1 h2⟩
  have h1 := isPreconnected_Ioo.subset_left_of_subset_union hU hV (disjoint_left.2 fun r h1 h2 => h2.2 h1.2) (fun r hr => by
    by_cases er : a r = b r; exacts [.inl ⟨hr, er⟩, .inr ⟨hr, er⟩]) ⟨t, ht, ht, e⟩
  exact fun r hr => (h1 hr).2

variable {f g P : ℂ → ℂ} {Y : Set ℂ}

/-- Lifts of paths on any interval. -/
lemma exists_path_lift_Ioo (hP : IsDiscCov P (ball 0 1) Y) (hY : IsOpen Y) {t₀ t₁ : ℝ} (h01 : t₀ < t₁) {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Ioo t₀ t₁)) (hγY : MapsTo γ (Ioo t₀ t₁) Y) {t : ℝ} (ht : t ∈ Ioo t₀ t₁) {z : ℂ} (hz : z ∈ upper) (he : (P ∘ uncayley) z = γ t) :
    ∃ b : ℝ → ℂ, ContinuousOn b (Ioo t₀ t₁) ∧ MapsTo b (Ioo t₀ t₁) upper ∧ (∀ r ∈ Ioo t₀ t₁, (P ∘ uncayley) (b r) = γ r) ∧ b t = z := by
  have hd : 0 < t₁ - t₀ := sub_pos.2 h01
  have m1 : MapsTo (fun r : ℝ => t₀ + r * (t₁ - t₀)) (Ioo 0 1) (Ioo t₀ t₁) := fun r hr => ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have m2 : MapsTo (fun r : ℝ => (r - t₀) / (t₁ - t₀)) (Ioo t₀ t₁) (Ioo 0 1) := fun r hr => ⟨div_pos (by linarith [hr.1]) hd, by rw [div_lt_one hd]; linarith [hr.2]⟩
  have e1 : ∀ r : ℝ, t₀ + (r - t₀) / (t₁ - t₀) * (t₁ - t₀) = r := fun r => by rw [div_mul_cancel₀ _ hd.ne']; ring
  obtain ⟨σ, s1, s2, s3, s4⟩ := exists_path_lift hP hY (hγ.comp (by fun_prop) m1) (hγY.comp m1) (m2 ht) hz (by rw [he, Function.comp_apply, e1])
  refine ⟨σ ∘ fun r => (r - t₀) / (t₁ - t₀), s1.comp (by fun_prop) m2, s2.comp m2, fun r hr => ?_, s4⟩
  rw [Function.comp_apply (f := σ), s3 _ (m2 hr), Function.comp_apply, e1]

/-- **An arc that crosses the lifted arc has a piece that crosses the arc.** `E` is the closed lifted arc from `τ'` to `o'`: over the half plane it consists of the image of the geodesic from `τ` to `o` under the branch `g` and of a part `X` that the path `σ` does not meet. `Z` cuts `σ` into pieces. The ends of the lifts `b` of the images of the pieces are assumed to exist and to be away from the ends of the translates of the geodesic. -/
theorem exists_linked_piece (hP : IsDiscCov P (ball 0 1) Y) (hY : IsOpen Y) (hf : Differentiable ℂ f) (hd : ∀ y, f y ∈ Y → deriv f y ≠ 0) (hg : Branch f (P ∘ uncayley) g) {τ o τ' o' : ℝ} {E X Z : Set ℂ} (hE : IsClosed E) (hEc : IsPreconnected E) (hEu : ∀ z ∈ E, 0 ≤ z.im)
    (hτ : (τ' : ℂ) ∈ E) (ho : (o' : ℂ) ∈ E) (hEr : ∀ x : ℝ, (x : ℂ) ∈ E → x = τ' ∨ x = o') (hEX : ∀ z ∈ E, z ∈ upper → z ∈ g '' geod τ o ∪ X) (hgX : ∀ w ∈ upper, g w ∉ X) (hZ : IsClosed (Z ∪ {z | z.im ≤ 0})) (hZE : Disjoint Z E)
    (hpole : ∀ m : Moebius, IsDeck (P ∘ uncayley) m → m.den τ ≠ 0 ∧ m.den o ≠ 0) {s s' : ℝ} {σ : ℝ → ℂ} (hσ : ContinuousOn σ (Icc 0 1)) (h0 : σ 0 = s) (h1 : σ 1 = s') (hσu : ∀ t ∈ Ioo (0 : ℝ) 1, σ t ∈ upper) (hσX : ∀ t ∈ Ioo (0 : ℝ) 1, σ t ∉ X) (hσY : ∀ t ∈ Ioo (0 : ℝ) 1, σ t ∉ Z → f ((P ∘ uncayley) (σ t)) ∈ Y)
    (hends : ∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ < t₁ → t₁ ≤ 1 → (t₀ = 0 ∨ σ t₀ ∈ Z) → (t₁ = 1 ∨ σ t₁ ∈ Z) → (∀ t ∈ Ioo t₀ t₁, σ t ∉ Z) → ∀ b : ℝ → ℂ, ContinuousOn b (Ioo t₀ t₁) → MapsTo b (Ioo t₀ t₁) upper → (∀ t ∈ Ioo t₀ t₁, (P ∘ uncayley) (b t) = f ((P ∘ uncayley) (σ t))) → EqOn (g ∘ b) σ (Ioo t₀ t₁) →
      ∃ u u' ε : ℝ, 0 < ε ∧ Tendsto b (𝓝[>] t₀) (𝓝 (u : ℂ)) ∧ Tendsto b (𝓝[<] t₁) (𝓝 (u' : ℂ)) ∧ ∀ m : Moebius, IsDeck (P ∘ uncayley) m → EqOn (g ∘ m.onPlane) g upper → ε ≤ |m.onLine τ - u| ∧ ε ≤ |m.onLine o - u| ∧ ε ≤ |m.onLine τ - u'| ∧ ε ≤ |m.onLine o - u'|)
    (hl : Links s s' τ' o') :
    ∃ (t₀ t₁ : ℝ) (b : ℝ → ℂ) (u u' : ℝ) (m : Moebius), 0 ≤ t₀ ∧ t₀ < t₁ ∧ t₁ ≤ 1 ∧ ((t₀ = 0 ∨ σ t₀ ∈ Z) ∧ (t₁ = 1 ∨ σ t₁ ∈ Z) ∧ ∀ t ∈ Ioo t₀ t₁, σ t ∉ Z) ∧ ContinuousOn b (Ioo t₀ t₁) ∧ MapsTo b (Ioo t₀ t₁) upper ∧ (∀ t ∈ Ioo t₀ t₁, (P ∘ uncayley) (b t) = f ((P ∘ uncayley) (σ t))) ∧ EqOn (g ∘ b) σ (Ioo t₀ t₁) ∧
      Tendsto b (𝓝[>] t₀) (𝓝 (u : ℂ)) ∧ Tendsto b (𝓝[<] t₁) (𝓝 (u' : ℂ)) ∧ IsDeck (P ∘ uncayley) m ∧ Links u u' (m.onLine τ) (m.onLine o) := by
  have hsE : ∀ x : ℝ, x = s ∨ x = s' → (x : ℂ) ∉ E := by
    intro x hx hxE
    have h2 : (s - τ') * (s' - o') * ((s - o') * (s' - τ')) ≠ 0 := ne_of_lt hl
    have a1 := left_ne_zero_of_mul (left_ne_zero_of_mul h2)
    have a2 := right_ne_zero_of_mul (left_ne_zero_of_mul h2)
    have a3 := left_ne_zero_of_mul (right_ne_zero_of_mul h2)
    have a4 := right_ne_zero_of_mul (right_ne_zero_of_mul h2)
    rcases hEr x hxE with h | h <;> rcases hx with h' | h' <;> subst h h'
    exacts [a1 (sub_self _), a4 (sub_self _), a3 (sub_self _), a2 (sub_self _)]
  have hnj : ¬ Joined E (σ 0) (σ 1) := by rw [h0, h1]; exact not_joined_of_links hE hEc hEu hτ ho hl
  obtain ⟨t₀, t₁, i0, i1, i2, z0, z1, hpc, n0, n1, hnj'⟩ := exists_piece hE hZ hZE hσ hσu (by rw [h0]; simp) (by rw [h1]; simp) (by rw [h0]; exact hsE s (.inl rfl)) (by rw [h1]; exact hsE s' (.inr rfl)) hnj
  have hsub : Icc t₀ t₁ ⊆ Icc 0 1 := Icc_subset_Icc i0 i2
  have hsubo : Ioo t₀ t₁ ⊆ Ioo 0 1 := Ioo_subset_Ioo i0 i2
  have hσi : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (σ t).im := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, h0]; simp
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h', h1]; simp
    · exact (show 0 < (σ t).im from hσu t ⟨h, h'⟩).le
  -- parts of the path off `E` join their ends
  have hjoin : ∀ {x y : ℝ}, x ∈ Icc t₀ t₁ → y ∈ Icc t₀ t₁ → x ≤ y → (∀ t ∈ Icc x y, σ t ∉ E) → Joined E (σ x) (σ y) := fun {x y} hx hy hxy h =>
    ⟨σ '' Icc x y, isPreconnected_Icc.image _ (hσ.mono ((Icc_subset_Icc hx.1 hy.2).trans hsub)), by rintro _ ⟨t, ht, rfl⟩; exact hσi t (hsub ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩),
      disjoint_left.2 (by rintro _ ⟨t, ht, rfl⟩; exact h t ht), ⟨x, ⟨le_rfl, hxy⟩, rfl⟩, ⟨y, ⟨hxy, le_rfl⟩, rfl⟩⟩
  -- the piece meets the lifted arc
  obtain ⟨r, hr, hrE⟩ : ∃ r ∈ Ioo t₀ t₁, σ r ∈ E := by
    by_contra hno
    push Not at hno
    refine hnj' (hjoin ⟨le_rfl, i1.le⟩ ⟨i1.le, le_rfl⟩ i1.le fun t ht => ?_)
    rcases eq_or_lt_of_le ht.1 with h | h
    · rwa [← h]
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rwa [h']
    · exact hno t ⟨h, h'⟩
  obtain ⟨w₀, hw₀, hgw⟩ : σ r ∈ g '' geod τ o := (hEX _ hrE (hσu r (hsubo hr))).resolve_right (hσX r (hsubo hr))
  obtain ⟨q1, q2, q3, q4⟩ := hP.halfPlane
  -- the lift of its image
  obtain ⟨b, b1, b2, b3, b4⟩ := exists_path_lift_Ioo hP hY i1 (γ := fun t => f ((P ∘ uncayley) (σ t))) (hf.continuous.comp_continuousOn (q1.continuousOn.comp (hσ.mono (Ioo_subset_Icc_self.trans hsub)) fun t ht => hσu t (hsubo ht)))
    (fun t ht => hσY t (hsubo ht) (hpc t ht)) hr hw₀.1 (by rw [← hgw, hg.eq _ hw₀.1])
  have hgb : EqOn (g ∘ b) σ (Ioo t₀ t₁) := by
    refine path_unique (F := f ∘ (P ∘ uncayley)) (hg.holo.continuousOn.comp b1 b2) (hσ.mono (Ioo_subset_Icc_self.trans hsub)) (fun t ht => ?_) (fun t ht => ?_) hr (by rw [Function.comp_apply, b4, hgw])
    · have hz := hg.maps (b2 ht)
      have hF : HasStrictDerivAt (f ∘ (P ∘ uncayley)) (deriv f ((P ∘ uncayley) (g (b t))) * deriv (P ∘ uncayley) (g (b t))) (g (b t)) := (hf.analyticAt _).hasStrictDerivAt.comp _ ((q1.analyticOnNhd isOpen_upper) _ hz).hasStrictDerivAt
      have h2 := hF.eventually_left_inverse (mul_ne_zero (hd _ (by rw [hg.eq _ (b2 ht)]; exact q2 (b2 ht))) (q3 _ hz))
      exact ⟨_, h2, fun x hx y hy e => by rw [← (show _ = x from hx), ← (show _ = y from hy)]; exact congrArg _ e⟩
    · exact (hg.eq _ (b2 ht)).trans (b3 t ht)
  obtain ⟨u, u', ε, hε, l1, l2, hfar⟩ := hends t₀ t₁ i0 i1 i2 z0 z1 hpc b b1 b2 b3 hgb
  by_contra hno
  -- times near the ends
  have near0 : ∀ᶠ t in 𝓝[>] t₀, ‖b t - u‖ < ε ∧ ∀ x ∈ Icc t₀ t, σ x ∉ E := by
    refine Filter.Eventually.and ?_ ?_
    · have := l1.eventually (Metric.ball_mem_nhds (u : ℂ) hε)
      filter_upwards [this] with t ht using mem_ball_iff_norm.1 ht
    · have h2 := ((hσ t₀ (hsub ⟨le_rfl, i1.le⟩)).mono hsub).eventually (hE.isOpen_compl.mem_nhds n0)
      obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
      filter_upwards [Ioo_mem_nhdsGT (lt_min i1 (by linarith : t₀ < t₀ + δ))] with t ht x hx
      have ht1 := lt_min_iff.1 ht.2
      exact h3 ⟨by rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2], hx.1, hx.2.trans ht1.1.le⟩
  have near1 : ∀ᶠ t in 𝓝[<] t₁, ‖b t - u'‖ < ε ∧ ∀ x ∈ Icc t t₁, σ x ∉ E := by
    refine Filter.Eventually.and ?_ ?_
    · have := l2.eventually (Metric.ball_mem_nhds (u' : ℂ) hε)
      filter_upwards [this] with t ht using mem_ball_iff_norm.1 ht
    · have h2 := ((hσ t₁ (hsub ⟨i1.le, le_rfl⟩)).mono hsub).eventually (hE.isOpen_compl.mem_nhds n1)
      obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
      filter_upwards [Ioo_mem_nhdsLT (max_lt i1 (by linarith : t₁ - δ < t₁))] with t ht x hx
      have ht1 := max_lt_iff.1 ht.1
      exact h3 ⟨by rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1], ht1.1.le.trans hx.1, hx.2⟩
  obtain ⟨mid, hmid⟩ := exists_between i1
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := (near0.and (Ioo_mem_nhdsGT hmid.1)).exists
  obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ := (near1.and (Ioo_mem_nhdsLT hmid.2)).exists
  have hxI : x ∈ Ioo t₀ t₁ := ⟨hx.1, hx.2.trans hmid.2⟩
  have hyI : y ∈ Ioo t₀ t₁ := ⟨hmid.1.trans hy.1, hy.2⟩
  -- a short cut in the half plane
  obtain ⟨A, A1, A2, A3, A4, A5⟩ := arc_avoids (b2 hxI) (b2 hyI)
  have hcut : Joined E (σ x) (σ y) := by
    refine ⟨g '' A, A1.image _ (hg.holo.continuousOn.mono A2), ?_, disjoint_left.2 ?_, ⟨_, A3, hgb hxI⟩, ⟨_, A4, hgb hyI⟩⟩
    · rintro _ ⟨z, hz, rfl⟩; exact (show 0 < (g z).im from hg.maps (A2 hz)).le
    · rintro _ ⟨z, hz, rfl⟩ hzE
      obtain ⟨w, hw, e⟩ := (hEX _ hzE (hg.maps (A2 hz))).resolve_right (hgX z (A2 hz))
      -- the two points differ by a deck transformation that `g` does not see
      have e1 : (P ∘ uncayley) w = (P ∘ uncayley) z := by rw [← hg.eq _ hw.1, e, hg.eq _ (A2 hz)]
      obtain ⟨m, m1, m2, -⟩ := q4 w hw.1 z (A2 hz) e1
      have m3 : EqOn (g ∘ m.onPlane) g upper := (hg.deck_right m2).eqOn hP hf hd hg hw.1 (by rw [Function.comp_apply, m1, e])
      obtain ⟨p1, p2⟩ := hpole m m2
      obtain ⟨f1, f2, f3, f4⟩ := hfar m m2 m3
      have hnl : ¬ Links u u' (m.onLine τ) (m.onLine o) := fun hlk => hno ⟨t₀, t₁, b, u, u', m, i0, i1, i2, ⟨z0, z1, hpc⟩, b1, b2, b3, hgb, l1, l2, m2, hlk⟩
      refine disjoint_left.1 (A5 _ _ (side_mul_pos hε f1 f2 f3 f4 hnl hx1 hy1)) hz ?_
      rw [← m1]; exact Moebius.map_geod hw p1 p2
  exact hnj' (((hjoin ⟨le_rfl, i1.le⟩ (Ioo_subset_Icc_self hxI) hx.1.le hx2).trans hcut).trans (hjoin (Ioo_subset_Icc_self hyI) ⟨i1.le, le_rfl⟩ hy.2.le hy2))

/-! ### Systems of arcs that are invariant -/

/-- The translates of the ends of the arc that `g` does not distinguish stay away from `u`. This holds if `u` is in an open side of the holes on which no translate of the arc ends. -/
def Away (Q g : ℂ → ℂ) (τ o u : ℝ) : Prop := ∃ ε > 0, ∀ m : Moebius, IsDeck Q m → EqOn (g ∘ m.onPlane) g upper → ε ≤ |m.onLine τ - u| ∧ ε ≤ |m.onLine o - u|

lemma away_of_open {Q : ℂ → ℂ} {τ o u : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hu : u ∈ J) (h : ∀ m : Moebius, IsDeck Q m → m.onLine τ ∉ J ∧ m.onLine o ∉ J) : Away Q g τ o u := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hJ u hu
  refine ⟨ε, hε, fun m hm _ => ⟨?_, ?_⟩⟩
  · by_contra hlt; exact (h m hm).1 (hb (by rw [mem_ball, Real.dist_eq]; exact not_le.1 hlt))
  · by_contra hlt; exact (h m hm).2 (hb (by rw [mem_ball, Real.dist_eq]; exact not_le.1 hlt))

/-- **A chain of lifts.** The path `σ` from `s` to `s'` stays off `X` and is cut by `Z` into pieces; the image under `f` of every piece lifts to a path between two points that are in the relation `R`, and that have the property `N`. This is the invariance of a system of arcs (2.10 in [2309.02107](https://arxiv.org/abs/2309.02107)), with ends in place of homotopy classes; `R` has to contain the trivial pairs too. -/
structure IsChain (f Q g : ℂ → ℂ) (Y X Z : Set ℂ) (R : ℝ → ℝ → Prop) (N : ℝ → Prop) (σ : ℝ → ℂ) (s s' : ℝ) : Prop where
  cont : ContinuousOn σ (Icc 0 1)
  zero : σ 0 = s
  one : σ 1 = s'
  inUpper : ∀ t ∈ Ioo (0 : ℝ) 1, σ t ∈ upper
  off : ∀ t ∈ Ioo (0 : ℝ) 1, σ t ∉ X
  inY : ∀ t ∈ Ioo (0 : ℝ) 1, σ t ∉ Z → f (Q (σ t)) ∈ Y
  pieces : ∀ t₀ t₁ : ℝ, 0 ≤ t₀ → t₀ < t₁ → t₁ ≤ 1 → (t₀ = 0 ∨ σ t₀ ∈ Z) → (t₁ = 1 ∨ σ t₁ ∈ Z) → (∀ t ∈ Ioo t₀ t₁, σ t ∉ Z) → ∀ b : ℝ → ℂ, ContinuousOn b (Ioo t₀ t₁) → MapsTo b (Ioo t₀ t₁) upper → (∀ t ∈ Ioo t₀ t₁, Q (b t) = f (Q (σ t))) → EqOn (g ∘ b) σ (Ioo t₀ t₁) →
    ∃ u u' : ℝ, Tendsto b (𝓝[>] t₀) (𝓝 (u : ℂ)) ∧ Tendsto b (𝓝[<] t₁) (𝓝 (u' : ℂ)) ∧ R u u' ∧ N u ∧ N u'

/-- **The second step of the alignment.** If no pair in `R` is linked with a translate of the arc from `τ` to `o`, then the ends of a chain with pieces in `R` are not linked with the lifted arc. So an arc that is disjoint from an invariant system has lifts that are disjoint from it. -/
theorem IsChain.not_links (hP : IsDiscCov P (ball 0 1) Y) (hY : IsOpen Y) (hf : Differentiable ℂ f) (hd : ∀ y, f y ∈ Y → deriv f y ≠ 0) (hg : Branch f (P ∘ uncayley) g) {τ o τ' o' : ℝ} {E X Z : Set ℂ} (hE : IsClosed E) (hEc : IsPreconnected E) (hEu : ∀ z ∈ E, 0 ≤ z.im)
    (hτ : (τ' : ℂ) ∈ E) (ho : (o' : ℂ) ∈ E) (hEr : ∀ x : ℝ, (x : ℂ) ∈ E → x = τ' ∨ x = o') (hEX : ∀ z ∈ E, z ∈ upper → z ∈ g '' geod τ o ∪ X) (hgX : ∀ w ∈ upper, g w ∉ X) (hZ : IsClosed (Z ∪ {z | z.im ≤ 0})) (hZE : Disjoint Z E)
    (hpole : ∀ m : Moebius, IsDeck (P ∘ uncayley) m → m.den τ ≠ 0 ∧ m.den o ≠ 0) {R : ℝ → ℝ → Prop} (hR : ∀ u u', R u u' → ∀ m : Moebius, IsDeck (P ∘ uncayley) m → ¬ Links u u' (m.onLine τ) (m.onLine o))
    {s s' : ℝ} {σ : ℝ → ℂ} (h : IsChain f (P ∘ uncayley) g Y X Z R (Away (P ∘ uncayley) g τ o) σ s s') : ¬ Links s s' τ' o' := by
  intro hl
  obtain ⟨t₀, t₁, b, u, u', m, i0, i1, i2, ⟨z0, z1, z2⟩, b1, b2, b3, b4, l1, l2, m1, hlk⟩ := exists_linked_piece hP hY hf hd hg hE hEc hEu hτ ho hEr hEX hgX hZ hZE hpole h.cont h.zero h.one h.inUpper h.off h.inY (fun t₀ t₁ i0 i1 i2 z0 z1 z2 b b1 b2 b3 b4 => by
    obtain ⟨u, u', l1, l2, -, ⟨ε, hε, n1⟩, ε', hε', n2⟩ := h.pieces t₀ t₁ i0 i1 i2 z0 z1 z2 b b1 b2 b3 b4
    exact ⟨u, u', min ε ε', lt_min hε hε', l1, l2, fun m hm hgm => ⟨(min_le_left _ _).trans (n1 m hm hgm).1, (min_le_left _ _).trans (n1 m hm hgm).2, (min_le_right _ _).trans (n2 m hm hgm).1, (min_le_right _ _).trans (n2 m hm hgm).2⟩⟩) hl
  obtain ⟨v, v', k1, k2, hv, -⟩ := h.pieces t₀ t₁ i0 i1 i2 z0 z1 z2 b b1 b2 b3 b4
  have : (𝓝[>] t₀).NeBot := nhdsGT_neBot t₀
  have : (𝓝[<] t₁).NeBot := nhdsLT_neBot t₁
  have e1 : u = v := by exact_mod_cast tendsto_nhds_unique l1 k1
  have e2 : u' = v' := by exact_mod_cast tendsto_nhds_unique l2 k2
  subst e1 e2
  exact hR _ _ hv m m1 hlk

end

end MLC.Waves
