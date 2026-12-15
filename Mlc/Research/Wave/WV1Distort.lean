import Mlc.Research.RecordArgument

/-!
# Robustness of the programme under bounded distortion of the widths

The virtual width of Problem 4.4 has no public definition (the survey gives a strategy, the
definitions are in the manuscript `[DKL]`), and any definition is determined only up to the choices
of the domains, the number of first returns retained, and a hybrid or quasiconformal conjugacy. This
module records what is robust under such choices, in the model of abstract widths
(`Mlc/Research/Degeneration.lean`).

* **`QuasiEquiv K T T'`**: two width towers with the same relative periods whose widths differ by a
  factor at most `K` at every level. It is an equivalence relation (`refl`, `symm`, `trans`).
* **Transfer of the lemmas.** A quasi-equivalence carries a priori bounds, the exponential bound,
  the cap on the jumps (at all levels and at the levels of large relative period), the dichotomy,
  and the linear dichotomy from one tower to the other, with the explicit changes of the constants
  `C ↦ K² C`, `B₀ ↦ K B₀`, `c ↦ c / K²`, `E ↦ E / K`. So the lemmas of the programme do not depend
  on the choice of the virtual width within a class of quasi-equivalent definitions. The one-step
  contraction transfers too, with `Δ ↦ K² Δ`.
* **Distortion that grows with the level.** The Teichmüller contraction of Dudko–Lyubich
  (arXiv:2309.02107, Proposition 2.7) compares the level `n` with a model of bounded width by a
  hybrid conjugacy of dilatation at most `Δ^n`, the product of `n` dilatations at most `Δ`. The
  arithmetic of that argument is `expGrowth_of_dilatation_chain`: widths bounded by the product of
  the dilatations times a bounded model width grow at most exponentially. A subadditive-in-the-log
  (submultiplicative) distortion with a one-step bound gives the product bound
  (`submul_le_pow`).

Nothing here constructs a conjugacy or a model: the dilatations and the model widths are the data of
the dictionary, and that they exist for the virtual levels is the open lemma `V.2.3`. The widths are
abstract positive numbers.
-/

namespace MLC.Research.WV1

open Finset

noncomputable section

/-- **`K`-quasi-equivalence of width towers**: the same relative periods, and the widths of every
level differ by a factor at most `K`. -/
structure QuasiEquiv (K : ℝ) (T T' : WidthTower) : Prop where
  one_le : 1 ≤ K
  rel_eq : ∀ k, T.rel k = T'.rel k
  le : ∀ k, T.width k ≤ K * T'.width k
  ge : ∀ k, T'.width k ≤ K * T.width k

namespace QuasiEquiv

variable {K K' : ℝ} {T T' T'' : WidthTower}

theorem refl (T : WidthTower) : QuasiEquiv 1 T T :=
  ⟨le_rfl, fun _ => rfl, fun k => by simp, fun k => by simp⟩

theorem symm (h : QuasiEquiv K T T') : QuasiEquiv K T' T :=
  ⟨h.one_le, fun k => (h.rel_eq k).symm, h.ge, h.le⟩

theorem trans (h : QuasiEquiv K T T') (h' : QuasiEquiv K' T' T'') :
    QuasiEquiv (K * K') T T'' := by
  have hK := h.one_le
  have hK' := h'.one_le
  refine ⟨by nlinarith, fun k => (h.rel_eq k).trans (h'.rel_eq k), fun k => ?_, fun k => ?_⟩
  · calc T.width k ≤ K * T'.width k := h.le k
      _ ≤ K * (K' * T''.width k) := mul_le_mul_of_nonneg_left (h'.le k) (by linarith)
      _ = K * K' * T''.width k := by ring
  · calc T''.width k ≤ K' * T'.width k := h'.ge k
      _ ≤ K' * (K * T.width k) := mul_le_mul_of_nonneg_left (h.ge k) (by linarith)
      _ = K * K' * T.width k := by ring

theorem period_eq (h : QuasiEquiv K T T') (k n : ℕ) : T.period k n = T'.period k n := by
  unfold WidthTower.period
  exact Finset.prod_congr rfl fun j _ => h.rel_eq (k + j)

theorem width_pos_K (h : QuasiEquiv K T T') : 0 < K := by linarith [h.one_le]

/-- A quasi-equivalence carries a priori bounds. -/
theorem aPrioriBounds (h : QuasiEquiv K T T') (hT : T.APrioriBounds) : T'.APrioriBounds := by
  obtain ⟨B, hB⟩ := hT
  exact ⟨K * B, fun k => (h.ge k).trans (mul_le_mul_of_nonneg_left (hB k) h.width_pos_K.le)⟩

/-- A quasi-equivalence carries the exponential bound. -/
theorem expGrowth (h : QuasiEquiv K T T') (hT : T.ExpGrowth) : T'.ExpGrowth := by
  obtain ⟨A, Δ, hΔ, hA⟩ := hT
  refine ⟨K * A, Δ, hΔ, fun k => ?_⟩
  calc T'.width k ≤ K * T.width k := h.ge k
    _ ≤ K * (A * Δ ^ k) := mul_le_mul_of_nonneg_left (hA k) h.width_pos_K.le
    _ = K * A * Δ ^ k := by ring

/-- A quasi-equivalence carries the one-step contraction, with `Δ ↦ K² |Δ|`. -/
theorem teichmuller (h : QuasiEquiv K T T') (hT : T.Teichmuller) : T'.Teichmuller := by
  intro P
  obtain ⟨Δ, hΔ⟩ := hT P
  refine ⟨K ^ 2 * |Δ|, fun k hk => ?_⟩
  have hK := h.width_pos_K
  have hk' : T.rel k ≤ P := (h.rel_eq k) ▸ hk
  have h1 := hΔ k hk'
  have hw := T.width_pos k
  have h2 : T.width (k + 1) ≤ |Δ| * T.width k :=
    h1.trans (mul_le_mul_of_nonneg_right (le_abs_self Δ) hw.le)
  calc T'.width (k + 1) ≤ K * T.width (k + 1) := h.ge (k + 1)
    _ ≤ K * (|Δ| * T.width k) := mul_le_mul_of_nonneg_left h2 hK.le
    _ ≤ K * (|Δ| * (K * T'.width k)) := by
        apply mul_le_mul_of_nonneg_left _ hK.le
        exact mul_le_mul_of_nonneg_left (h.le k) (abs_nonneg _)
    _ = K ^ 2 * |Δ| * T'.width k := by ring

/-- A quasi-equivalence carries the cap on the jumps, with `C₀ ↦ K² C₀` and `B₀ ↦ K B₀`. -/
theorem jumpCap {C₀ B₀ : ℝ} (h : QuasiEquiv K T T') (hC₀ : 0 ≤ C₀) (hT : T.JumpCap C₀ B₀) :
    T'.JumpCap (K ^ 2 * C₀) (K * B₀) := by
  intro m hm
  have hK := h.width_pos_K
  have hj : T.Jumps C₀ m := by
    unfold WidthTower.Jumps at hm ⊢
    have h1 : K ^ 2 * C₀ * (T.width m / K) ≤ K ^ 2 * C₀ * T'.width m := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ hK]
      linarith [h.le m]
    have h2 : K ^ 2 * C₀ * (T.width m / K) = K * (C₀ * T.width m) := by
      field_simp
    have h3 := h.ge (m + 1)
    nlinarith
  exact (h.ge (m + 1)).trans (mul_le_mul_of_nonneg_left (hT m hj) hK.le)

/-- A quasi-equivalence carries the cap at the levels of large relative period. -/
theorem largePeriodJumpCap {P₀ : ℕ} {C₀ B₀ : ℝ} (h : QuasiEquiv K T T') (hC₀ : 0 ≤ C₀)
    (hT : T.LargePeriodJumpCap P₀ C₀ B₀) : T'.LargePeriodJumpCap P₀ (K ^ 2 * C₀) (K * B₀) := by
  intro m hP hm
  have hK := h.width_pos_K
  have hj : T.Jumps C₀ m := by
    unfold WidthTower.Jumps at hm ⊢
    have h1 : K ^ 2 * C₀ * (T.width m / K) ≤ K ^ 2 * C₀ * T'.width m := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ hK]
      linarith [h.le m]
    have h2 : K ^ 2 * C₀ * (T.width m / K) = K * (C₀ * T.width m) := by
      field_simp
    have h3 := h.ge (m + 1)
    nlinarith
  exact (h.ge (m + 1)).trans
    (mul_le_mul_of_nonneg_left (hT m ((h.rel_eq m) ▸ hP) hj) hK.le)

/-- **The amplification transfers.** `c p W_{k+n} − E(p) ≤ W_k` for `T` gives
`(c/K²) p W'_{k+n} − E(p)/K ≤ W'_k` for `T'`. -/
theorem amplifies_transfer (h : QuasiEquiv K T T') {c : ℝ} (hc : 0 ≤ c) {E : ℕ → ℝ} {k n : ℕ}
    (hA : T.Amplifies c E k n) : T'.Amplifies (c / K ^ 2) (fun p => E p / K) k n := by
  have hK := h.width_pos_K
  unfold WidthTower.Amplifies at hA ⊢
  rw [← h.period_eq k n]
  have hp : (0 : ℝ) ≤ (T.period k n : ℝ) := Nat.cast_nonneg _
  have h1 : T'.width (k + n) / K ≤ T.width (k + n) := by
    rw [div_le_iff₀ hK]; linarith [h.ge (k + n)]
  have h2 : c * (T.period k n : ℝ) * (T'.width (k + n) / K) ≤
      c * (T.period k n : ℝ) * T.width (k + n) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : T.width k / K ≤ T'.width k := by
    rw [div_le_iff₀ hK]; linarith [h.le k]
  have h4 : (c * (T.period k n : ℝ) * (T'.width (k + n) / K) - E (T.period k n)) / K ≤
      T.width k / K := by
    apply div_le_div_of_nonneg_right _ hK.le
    linarith
  have h5 : c / K ^ 2 * (T.period k n : ℝ) * T'.width (k + n) - E (T.period k n) / K =
      (c * (T.period k n : ℝ) * (T'.width (k + n) / K) - E (T.period k n)) / K := by
    field_simp
  show c / K ^ 2 * (T.period k n : ℝ) * T'.width (k + n) - E (T.period k n) / K ≤ T'.width k
  rw [h5]
  exact h4.trans h3

/-- **The jump transfers**, with the factor `K² C` for `T` and `C` for `T'`. -/
theorem jumps_transfer (h : QuasiEquiv K T T') {C : ℝ} (hC : 0 ≤ C) {m : ℕ}
    (hJ : T.Jumps (K ^ 2 * C) m) : T'.Jumps C m := by
  have hK := h.width_pos_K
  unfold WidthTower.Jumps at hJ ⊢
  have h1 := h.le (m + 1)
  have h2 := h.ge m
  have h3 : K * C * T'.width m ≤ K * C * (K * T.width m) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : K * (C * T'.width m) ≤ K * T'.width (m + 1) := by nlinarith
  exact le_of_mul_le_mul_left h4 hK

/-- A quasi-equivalence carries the dichotomy: the constants become `c / K²` and `E / K`, and the
threshold `C` becomes `K² C`. -/
theorem dichotomy (h : QuasiEquiv K T T') (hT : T.Dichotomy) : T'.Dichotomy := by
  intro C hC
  have hK := h.width_pos_K
  obtain ⟨c, hc, E, hE⟩ := hT (K ^ 2 * C) (by positivity)
  refine ⟨c / K ^ 2, by positivity, fun p => E p / K, fun k n => ?_⟩
  rcases hE k n with hA | hJ
  · exact Or.inl (h.amplifies_transfer hc.le hA)
  · exact Or.inr (h.jumps_transfer hC.le hJ)

/-- A quasi-equivalence carries the linear dichotomy: the error `A p` becomes `(A / K) p`. -/
theorem linearDichotomy (h : QuasiEquiv K T T') (hT : T.LinearDichotomy) : T'.LinearDichotomy := by
  intro C hC
  have hK := h.width_pos_K
  obtain ⟨c, hc, A, hA, hE⟩ := hT (K ^ 2 * C) (by positivity)
  refine ⟨c / K ^ 2, by positivity, A / K, by positivity, fun k n => ?_⟩
  rcases hE k n with hAm | hJ
  · left
    have := h.amplifies_transfer hc.le hAm
    have e : (fun p : ℕ => (fun p : ℕ => A * (p : ℝ)) p / K) = fun p : ℕ => A / K * (p : ℝ) := by
      funext p
      ring
    rw [e] at this
    exact this
  · exact Or.inr (h.jumps_transfer hC.le hJ)

end QuasiEquiv

/-! ### Distortion that grows with the level -/

/-- **The product of the dilatations of the steps is at most `Δ^k`.** -/
theorem prod_dilatation_le {D : ℕ → ℝ} {Δ : ℝ} (h0 : ∀ j, 0 ≤ D j) (h1 : ∀ j, D j ≤ Δ) (k : ℕ) :
    ∏ j ∈ range k, D j ≤ Δ ^ k := by
  calc ∏ j ∈ range k, D j ≤ ∏ _j ∈ range k, Δ :=
        Finset.prod_le_prod₀ (fun j _ => h0 j) (fun j _ => h1 j)
    _ = Δ ^ k := by simp

/-- **A submultiplicative distortion with a one-step bound is at most `Δ^k`.** The dilatation of the
composition of two conjugacies is at most the product of their dilatations: `κ (m + n) ≤ κ m κ n`,
and the restriction of a conjugacy to a deeper renormalization level does not increase it. -/
theorem submul_le_pow {κ : ℕ → ℝ} {Δ : ℝ} (hκ0 : ∀ n, 0 ≤ κ n)
    (hsub : ∀ m n, κ (m + n) ≤ κ m * κ n) (hone : κ 1 ≤ Δ) (hzero : κ 0 ≤ 1) :
    ∀ n, κ n ≤ Δ ^ n := by
  intro n
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
    calc κ (n + 1) ≤ κ n * κ 1 := hsub n 1
      _ ≤ Δ ^ n * Δ := mul_le_mul ih hone (hκ0 1) (le_trans (hκ0 n) ih)
      _ = Δ ^ (n + 1) := by ring

/-- **The arithmetic of the Teichmüller contraction** (the proof of Proposition 2.7 of
Dudko–Lyubich, arXiv:2309.02107). If the width of the level `k` is at most the product of `k`
dilatations, each at most `Δ`, times the width of a model level, and the model widths are bounded,
then the widths grow at most exponentially. -/
theorem expGrowth_of_dilatation_chain {T : WidthTower} {D Wm : ℕ → ℝ} {Δ B : ℝ}
    (hΔ : 0 < Δ) (hD0 : ∀ j, 0 ≤ D j) (hD1 : ∀ j, D j ≤ Δ)
    (hmodel : ∀ k, Wm k ≤ B) (hdist : ∀ k, T.width k ≤ (∏ j ∈ range k, D j) * Wm k) :
    T.ExpGrowth := by
  refine ⟨B, Δ, hΔ, fun k => ?_⟩
  have hP0 : 0 ≤ ∏ j ∈ range k, D j := Finset.prod_nonneg fun j _ => hD0 j
  have hWm0 : 0 ≤ Wm k := by
    by_contra hneg
    push_neg at hneg
    have h1 := hdist k
    have h2 := T.width_pos k
    nlinarith [mul_nonneg hP0 (neg_nonneg.2 hneg.le)]
  calc T.width k ≤ (∏ j ∈ range k, D j) * Wm k := hdist k
    _ ≤ Δ ^ k * B := mul_le_mul (prod_dilatation_le hD0 hD1 k) (hmodel k) hWm0 (by positivity)
    _ = B * Δ ^ k := by ring

end

end MLC.Research.WV1
