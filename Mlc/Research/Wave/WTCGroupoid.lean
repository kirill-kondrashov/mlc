import Mathlib

/-!
# The dilatation groupoid: why the width of the renormalization levels grows at most exponentially

The proof of Proposition 2.7 of Dudko–Lyubich (arXiv:2309.02107, §2.5) uses three facts and no
other analysis.

1. A conjugacy between two quadratic-like germs restricts to a conjugacy between their
   renormalizations with the same dilatation ("the restriction of a qc conjugacy to deeper
   renormalization levels can only decrease the dilatation"). This is a tautology of the definition
   of the Teichmüller distance, not a Schwarz lemma.
2. Dilatations multiply under composition of conjugacies.
3. The extremal width is `K`-quasi-invariant under a `K`-quasiconformal conjugacy (the easy half of
   Kerckhoff's formula, due to Grötzsch and Ahlfors).

This module formalizes exactly this skeleton, with no metric and no dynamics.

* **`ConjGroupoid X`**: `Conj x y K` says that there is an admissible conjugacy `x ⇝ y` of
  dilatation at most `K`; it is reflexive, symmetric, multiplicative (`trans`), monotone in `K`, and
  `K ≥ 1`. `G.Restricts R` is fact 1 for the operator `R`; `G.QuasiInvariant W` is fact 3.
* **`conj_iterate`**: if the model orbit `a k` has `Conj (R (a k)) (a (k+1)) (K k)` (the compactness
  of the types of bounded period), then `R^n (a 0)` is conjugate to `a n` with dilatation
  `∏_{k<n} K k` (Proposition 2.7: the composition of `n` conjugacies has dilatation `≤ Δ^n`).
* **`width_iterate_le_prod`**, **`width_iterate_le_pow`**: the width of the `n`-th renormalization is
  at most `(∏ K k) · w₀`, hence `w₀ Δ^n` for a uniform displacement `Δ`.
* **`expGrowth_of_conj`**: this is the exponential bound `WidthTower.ExpGrowth` of the sources.
* **Typed displacement.** If the one-step displacement depends on the pair of consecutive relative
  periods, `K k = κ (rel k) (rel (k+1))`, a base exists exactly when `κ` is bounded on the
  periods that occur: `exists_base_of_bounded_periods` (finitely many types) and
  `width_iterate_le_pow_of_uniform` (a bound of `κ` that is uniform in the periods).
* **`ConjGroupoid.ofPseudoMetric`**: the metric model of `Mlc/Research/ContractionModel.lean`
  (a `1`-Lipschitz `R` and `W x ≤ exp (2 dist x y) W y`) is an instance
  (`restricts_of_lipschitz`, `quasiInvariant_of_exp`), so `width_iterate_le` there is a special case
  of `width_iterate_le_prod`.
* **The phase diagram of the contraction.** For a `L`-Lipschitz step the escape from the model orbit
  is `d ∑_{i<n} L^i` (`dist_iterate_le_escapeBound`, attained: `lipschitz_orbit_eq`): bounded for
  `L < 1` (`escapeBound_le_of_lt_one`, which gives bounded widths: the strong Schwarz lemma of
  Avila–Lyubich gives a priori bounds), linear for `L = 1` (the weak Schwarz lemma: exponential
  width, the published form), and exponential for `L > 1` (double exponential width, attained in
  `width_double_exp_attained`). So non-expansion is what makes the published bound exponential and
  not worse.
* **Composition of steps.** The displacement of a composite of non-expanding steps is the product
  of the displacements of its factors (`displacement_comp`): the bookkeeping for a level at which
  the step is a renormalization followed or preceded by a regularization.

Not modelled: what the structures, the conjugacies, `R` and `W` are; that `R` restricts conjugacies
and `W` is quasi-invariant are the two facts above, proved in the literature for quadratic-like
maps, and are hypotheses here.
-/

namespace MLC.Research.WTC

open Finset

noncomputable section

/-- **A conjugacy groupoid.** `Conj x y K` says that there is an admissible conjugacy (a hybrid
conjugacy, in the application) from `x` to `y` whose dilatation is at most `K`. -/
structure ConjGroupoid (X : Type*) where
  Conj : X → X → ℝ → Prop
  refl : ∀ x, Conj x x 1
  symm : ∀ {x y K}, Conj x y K → Conj y x K
  trans : ∀ {x y z K L}, Conj x y K → Conj y z L → Conj x z (K * L)
  mono : ∀ {x y K L}, Conj x y K → K ≤ L → Conj x y L
  one_le : ∀ {x y K}, Conj x y K → 1 ≤ K

namespace ConjGroupoid

variable {X Y Z : Type*} (G : ConjGroupoid X) (H : ConjGroupoid Y) (J : ConjGroupoid Z)

/-- `R` restricts conjugacies without increasing their dilatation: a conjugacy between `x` and `y`
of dilatation `K` restricts to a conjugacy between `R x` and `R y` of dilatation `K`. -/
def Restricts (R : X → Y) : Prop := ∀ {x y K}, G.Conj x y K → H.Conj (R x) (R y) K

/-- The width `W` is quasi-invariant: a conjugacy of dilatation `K` from `x` to `y` gives
`W x ≤ K W y`. -/
def QuasiInvariant (W : X → ℝ) : Prop := ∀ {x y K}, G.Conj x y K → W x ≤ K * W y

/-- The identity restricts conjugacies. -/
theorem restricts_id : G.Restricts G id := fun h => h

/-- A composite of two steps that restrict conjugacies restricts conjugacies. -/
theorem restricts_comp {R : X → Y} {S : Y → Z} (hR : G.Restricts H R) (hS : H.Restricts J S) :
    G.Restricts J (S ∘ R) := fun h => hS (hR h)

/-- **The displacement of a composite step is the product of the displacements of its factors.**
If `R` restricts conjugacies, `R a` is conjugate to `b` with dilatation `K₁`, and `S b` is conjugate
to `c` with dilatation `K₂`, then `S (R a)` is conjugate to `c` with dilatation `K₁ K₂`, whenever
`S` restricts conjugacies. -/
theorem displacement_comp {R : X → Y} {S : Y → Z} (hS : H.Restricts J S) {a : X} {b : Y} {c : Z}
    {K₁ K₂ : ℝ} (h₁ : H.Conj (R a) b K₁) (h₂ : J.Conj (S b) c K₂) :
    J.Conj (S (R a)) c (K₁ * K₂) :=
  J.trans (hS h₁) h₂

/-- **Dilatations multiply along the orbit** (Proposition 2.7 of Dudko–Lyubich). If `R` restricts
conjugacies and the model orbit satisfies `Conj (R (a k)) (a (k+1)) (K k)`, then `R^[n] (a 0)` is
conjugate to `a n` with dilatation at most `∏_{k<n} K k`. -/
theorem conj_iterate {R : X → X} (hR : G.Restricts G R) (a : ℕ → X) (K : ℕ → ℝ)
    (hstep : ∀ k, G.Conj (R (a k)) (a (k + 1)) (K k)) (n : ℕ) :
    G.Conj (R^[n] (a 0)) (a n) (∏ k ∈ range n, K k) := by
  induction n with
  | zero => simpa using G.refl (a 0)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Finset.prod_range_succ]
    exact G.trans (hR ih) (hstep n)

/-- **The width along the orbit** is at most `(∏_{k<n} K k) w₀` if the model widths are at most
`w₀`. -/
theorem width_iterate_le_prod {R : X → X} (hR : G.Restricts G R) {W : X → ℝ}
    (hW : G.QuasiInvariant W) (a : ℕ → X) (K : ℕ → ℝ)
    (hstep : ∀ k, G.Conj (R (a k)) (a (k + 1)) (K k)) {w₀ : ℝ} (hw : ∀ k, W (a k) ≤ w₀) (n : ℕ) :
    W (R^[n] (a 0)) ≤ (∏ k ∈ range n, K k) * w₀ := by
  have hc := G.conj_iterate hR a K hstep n
  have hP : 0 ≤ ∏ k ∈ range n, K k :=
    Finset.prod_nonneg fun k _ => (zero_le_one.trans (G.one_le (hstep k)))
  calc W (R^[n] (a 0)) ≤ (∏ k ∈ range n, K k) * W (a n) := hW hc
    _ ≤ (∏ k ∈ range n, K k) * w₀ := mul_le_mul_of_nonneg_left (hw n) hP

/-- **A uniform one-step displacement `Δ` gives the exponential bound `w₀ Δ^n`.** -/
theorem width_iterate_le_pow {R : X → X} (hR : G.Restricts G R) {W : X → ℝ}
    (hW : G.QuasiInvariant W) (hW0 : ∀ x, 0 ≤ W x) (a : ℕ → X) (K : ℕ → ℝ)
    (hstep : ∀ k, G.Conj (R (a k)) (a (k + 1)) (K k)) {Δ w₀ : ℝ} (hΔ : ∀ k, K k ≤ Δ)
    (hw : ∀ k, W (a k) ≤ w₀) (n : ℕ) : W (R^[n] (a 0)) ≤ w₀ * Δ ^ n := by
  have h1 := G.width_iterate_le_prod hR hW a K hstep hw n
  have hw0 : 0 ≤ w₀ := (hW0 (a 0)).trans (hw 0)
  have h2 : ∏ k ∈ range n, K k ≤ Δ ^ n := by
    calc ∏ k ∈ range n, K k ≤ ∏ _k ∈ range n, Δ :=
          Finset.prod_le_prod₀ (fun k _ => zero_le_one.trans (G.one_le (hstep k))) fun k _ => hΔ k
      _ = Δ ^ n := by simp
  calc W (R^[n] (a 0)) ≤ (∏ k ∈ range n, K k) * w₀ := h1
    _ ≤ Δ ^ n * w₀ := mul_le_mul_of_nonneg_right h2 hw0
    _ = w₀ * Δ ^ n := mul_comm _ _

end ConjGroupoid

/-! ### The typed displacement: a base exists exactly when the displacement is bounded -/

/-- If the displacement of the step depends on the pair of consecutive relative periods and the
periods are bounded by `P`, only finitely many pairs occur, so the displacement is bounded. This is
where the bound `p̄` on the relative periods enters Proposition 2.7. -/
theorem exists_base_of_bounded_periods (κ : ℕ → ℕ → ℝ) (P : ℕ) :
    ∃ Δ : ℝ, ∀ p p' : ℕ, p ≤ P → p' ≤ P → κ p p' ≤ Δ := by
  refine ⟨∑ p ∈ range (P + 1), ∑ p' ∈ range (P + 1), |κ p p'|, fun p p' hp hp' => ?_⟩
  have h1 : |κ p p'| ≤ ∑ q ∈ range (P + 1), |κ p q| :=
    Finset.single_le_sum (f := fun q => |κ p q|) (fun q _ => abs_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le hp'))
  have h2 : ∑ q ∈ range (P + 1), |κ p q| ≤
      ∑ r ∈ range (P + 1), ∑ q ∈ range (P + 1), |κ r q| :=
    Finset.single_le_sum (f := fun r => ∑ q ∈ range (P + 1), |κ r q|)
      (fun r _ => Finset.sum_nonneg fun q _ => abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hp))
  exact (le_abs_self _).trans (h1.trans h2)

/-- **The exponential bound from a typed displacement bounded uniformly in the periods.** For a
tower of structures with relative periods `rel k` whose model step has the displacement
`κ (rel k) (rel (k+1))`, a bound `κ ≤ Δ` that does not depend on the periods gives `w₀ Δ^n`
for every tower, bounded type or not. -/
theorem width_iterate_le_pow_of_uniform {X : Type*} (G : ConjGroupoid X) {R : X → X}
    (hR : G.Restricts G R) {W : X → ℝ} (hW : G.QuasiInvariant W) (hW0 : ∀ x, 0 ≤ W x)
    (a : ℕ → X) (rel : ℕ → ℕ) (κ : ℕ → ℕ → ℝ)
    (hstep : ∀ k, G.Conj (R (a k)) (a (k + 1)) (κ (rel k) (rel (k + 1)))) {Δ w₀ : ℝ}
    (hΔ : ∀ p p' : ℕ, κ p p' ≤ Δ) (hw : ∀ k, W (a k) ≤ w₀) (n : ℕ) :
    W (R^[n] (a 0)) ≤ w₀ * Δ ^ n :=
  G.width_iterate_le_pow hR hW hW0 a (fun k => κ (rel k) (rel (k + 1))) hstep
    (fun _ => hΔ _ _) hw n

/-- **The exponential bound for a tower of bounded relative period.** -/
theorem width_iterate_le_pow_of_bounded {X : Type*} (G : ConjGroupoid X) {R : X → X}
    (hR : G.Restricts G R) {W : X → ℝ} (hW : G.QuasiInvariant W) (hW0 : ∀ x, 0 ≤ W x)
    (a : ℕ → X) (rel : ℕ → ℕ) (κ : ℕ → ℕ → ℝ) {P : ℕ} (hP : ∀ k, rel k ≤ P)
    (hstep : ∀ k, G.Conj (R (a k)) (a (k + 1)) (κ (rel k) (rel (k + 1)))) {w₀ : ℝ}
    (hw : ∀ k, W (a k) ≤ w₀) :
    ∃ Δ : ℝ, ∀ n, W (R^[n] (a 0)) ≤ w₀ * Δ ^ n := by
  obtain ⟨Δ, hΔ⟩ := exists_base_of_bounded_periods κ P
  exact ⟨Δ, fun n => G.width_iterate_le_pow hR hW hW0 a (fun k => κ (rel k) (rel (k + 1)))
    hstep (fun k => hΔ _ _ (hP k) (hP (k + 1))) hw n⟩

/-- **The tower of widths of the renormalization orbit has the exponential bound** `ExpGrowth` of
the sources. -/
theorem expGrowth_of_conj {X : Type*} (G : ConjGroupoid X) {R : X → X} (hR : G.Restricts G R)
    {W : X → ℝ} (hW : G.QuasiInvariant W) (hW0 : ∀ x, 0 ≤ W x) (a : ℕ → X) (K : ℕ → ℝ)
    (hstep : ∀ k, G.Conj (R (a k)) (a (k + 1)) (K k)) {Δ w₀ : ℝ} (hΔ : ∀ k, K k ≤ Δ)
    (hw : ∀ k, W (a k) ≤ w₀) (w : ℕ → ℝ) (hwW : ∀ n, w n = W (R^[n] (a 0))) :
    ∃ A Δ' : ℝ, 0 < Δ' ∧ ∀ n, w n ≤ A * Δ' ^ n := by
  have hΔ1 : 1 ≤ Δ := (G.one_le (hstep 0)).trans (hΔ 0)
  exact ⟨w₀, Δ, by linarith, fun n => by
    rw [hwW n]
    exact G.width_iterate_le_pow hR hW hW0 a K hstep hΔ hw n⟩

/-! ### The metric model is an instance -/

/-- A pseudo-metric space is a conjugacy groupoid: `Conj x y K` iff `1 ≤ K` and
`dist x y ≤ (log K) / 2` (the Teichmüller distance of dilatation `K` is `(log K) / 2`). -/
def ConjGroupoid.ofPseudoMetric (X : Type*) [PseudoMetricSpace X] : ConjGroupoid X where
  Conj x y K := 1 ≤ K ∧ dist x y ≤ Real.log K / 2
  refl x := ⟨le_rfl, by simp⟩
  symm := fun ⟨h1, h2⟩ => ⟨h1, by rwa [dist_comm]⟩
  trans := by
    rintro x y z K L ⟨hK, h1⟩ ⟨hL, h2⟩
    refine ⟨by nlinarith, ?_⟩
    have hK0 : 0 < K := by linarith
    have hL0 : 0 < L := by linarith
    rw [Real.log_mul hK0.ne' hL0.ne']
    linarith [dist_triangle x y z]
  mono := by
    rintro x y K L ⟨hK, h1⟩ hKL
    refine ⟨hK.trans hKL, h1.trans ?_⟩
    have := Real.log_le_log (by linarith) hKL
    linarith
  one_le := fun ⟨h, _⟩ => h

/-- A `1`-Lipschitz map restricts the conjugacies of the metric groupoid. -/
theorem restricts_of_lipschitz {X : Type*} [PseudoMetricSpace X] {R : X → X}
    (hR : LipschitzWith 1 R) :
    (ConjGroupoid.ofPseudoMetric X).Restricts (ConjGroupoid.ofPseudoMetric X) R := by
  rintro x y K ⟨hK, h⟩
  refine ⟨hK, ?_⟩
  have h1 : dist (R x) (R y) ≤ dist x y := by simpa using hR.dist_le_mul x y
  exact h1.trans h

/-- The width inequality `W x ≤ exp (2 dist x y) W y` of the metric model is the
quasi-invariance of the metric groupoid. -/
theorem quasiInvariant_of_exp {X : Type*} [PseudoMetricSpace X] {W : X → ℝ} (hW0 : ∀ x, 0 ≤ W x)
    (hW : ∀ x y, W x ≤ Real.exp (2 * dist x y) * W y) :
    (ConjGroupoid.ofPseudoMetric X).QuasiInvariant W := by
  rintro x y K ⟨hK, h⟩
  have hK0 : 0 < K := by linarith
  have h1 : Real.exp (2 * dist x y) ≤ K := by
    calc Real.exp (2 * dist x y) ≤ Real.exp (Real.log K) := Real.exp_le_exp.2 (by linarith)
      _ = K := Real.exp_log hK0
  exact (hW x y).trans (mul_le_mul_of_nonneg_right h1 (hW0 y))

/-! ### The phase diagram of the contraction -/

/-- The recursion of the escape from the model orbit for an `L`-Lipschitz step: `e₀ = 0` and
`e_{n+1} = L e_n + δ_n`. -/
def escapeBound (L : ℝ) (δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => L * escapeBound L δ n + δ n

/-- **The escape from the model orbit for an `L`-Lipschitz step.** -/
theorem dist_iterate_le_escapeBound {X : Type*} [PseudoMetricSpace X] {R : X → X} {L : NNReal}
    (hR : LipschitzWith L R) (a : ℕ → X) (δ : ℕ → ℝ)
    (hδ : ∀ k, dist (R (a k)) (a (k + 1)) ≤ δ k) (n : ℕ) :
    dist (R^[n] (a 0)) (a n) ≤ escapeBound (L : ℝ) δ n := by
  induction n with
  | zero => simp [escapeBound]
  | succ n ih =>
    rw [Function.iterate_succ_apply', escapeBound]
    have h1 : dist (R (R^[n] (a 0))) (R (a n)) ≤ L * dist (R^[n] (a 0)) (a n) :=
      hR.dist_le_mul _ _
    have h2 := dist_triangle (R (R^[n] (a 0))) (R (a n)) (a (n + 1))
    have h3 : (L : ℝ) * dist (R^[n] (a 0)) (a n) ≤ L * escapeBound (L : ℝ) δ n :=
      mul_le_mul_of_nonneg_left ih L.coe_nonneg
    linarith [hδ n]

/-- For a constant displacement `d` the escape is `d ∑_{i<n} L^i`. -/
theorem escapeBound_const (L d : ℝ) (n : ℕ) :
    escapeBound L (fun _ => d) n = d * ∑ i ∈ range n, L ^ i := by
  induction n with
  | zero => simp [escapeBound]
  | succ n ih =>
    rw [escapeBound, ih, geom_sum_succ]
    ring

/-- **A strictly contracting step has bounded escape** `d / (1 - L)`: the strong Schwarz lemma of
Avila–Lyubich turns a bounded model displacement into a bounded distance, hence (with a
quasi-invariant width) into bounded widths. -/
theorem escapeBound_le_of_lt_one {L d : ℝ} (hL0 : 0 ≤ L) (hL : L < 1) (hd : 0 ≤ d) (n : ℕ) :
    escapeBound L (fun _ => d) n ≤ d / (1 - L) := by
  rw [escapeBound_const]
  have hne : 0 < 1 - L := by linarith
  have h1 : (∑ i ∈ range n, L ^ i) * (1 - L) ≤ 1 := by
    rw [geom_sum_mul_neg]
    have : 0 ≤ L ^ n := pow_nonneg hL0 n
    linarith
  have h2 : ∑ i ∈ range n, L ^ i ≤ 1 / (1 - L) := by
    rw [le_div_iff₀ hne]
    exact h1
  calc d * ∑ i ∈ range n, L ^ i ≤ d * (1 / (1 - L)) := mul_le_mul_of_nonneg_left h2 hd
    _ = d / (1 - L) := by rw [mul_one_div]

/-- **The orbit of an expanding affine step escapes at the rate of the recursion**: for
`R x = L x + d` on `ℝ` and the model orbit `a k = 0` the bound of `dist_iterate_le_escapeBound` is
attained. -/
theorem lipschitz_orbit_eq (L d : ℝ) (n : ℕ) :
    (fun x : ℝ => L * x + d)^[n] 0 = escapeBound L (fun _ => d) n := by
  induction n with
  | zero => simp [escapeBound]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, escapeBound]

/-- The affine step `x ↦ L x + d` is `L`-Lipschitz. -/
theorem lipschitzWith_affine (L : NNReal) (d : ℝ) :
    LipschitzWith L (fun x : ℝ => (L : ℝ) * x + d) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  have : (L : ℝ) * x + d - ((L : ℝ) * y + d) = (L : ℝ) * (x - y) := by ring
  rw [this, abs_mul, abs_of_nonneg L.coe_nonneg]

/-- **A step that expands gives a doubly exponential width.** On `ℝ` with the width
`W x = exp (2 x)` (so that `W x ≤ exp (2 dist x y) W y`), the step `x ↦ L x + d` is `L`-Lipschitz
with a model displacement `d`, and the width of the `n`-th iterate of the model point `0` is
`exp (2 d ∑_{i<n} L^i)`: for `L > 1` the exponent grows like `L^n`. The `1`-Lipschitz case is the
published exponential bound `exp (2 d n)`. -/
theorem width_double_exp_attained (L d : ℝ) (n : ℕ) :
    Real.exp (2 * (fun x : ℝ => L * x + d)^[n] 0) = Real.exp (2 * (d * ∑ i ∈ range n, L ^ i)) := by
  rw [lipschitz_orbit_eq, escapeBound_const]

end

end MLC.Research.WTC
