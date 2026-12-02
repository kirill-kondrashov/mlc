import Mlc.Research.Degeneration
import Mlc.Research.NestModulus
import Mlc.Research.RectangleModulus

/-!
# The main term of the amplification: the parallel law for vertical rectangles

The survey of Dudko (arXiv:2512.24171, (4.1)–(4.2)) defines the degeneration of a level
`f : U → V` as the extremal width `W(f)` of the family of curves joining the filled Julia set `K`
to `∂V` in `V ∖ K`, and obtains the lower bound `W(f) ≥ W^ver ≳ p W(f₁) - O_p(1)` from the fact that
the vertical rectangles around the `p` small Julia sets live in disjoint regions, so their widths
add up (the parallel law). This module proves that step in the language of
`Mlc/Research/ExtremalLength.lean`.

* `verticalFamily A K B`: the length measures of the `C¹` curves that start in `K`, end in `B` and
  run through `A` in between; `levelWidth K V` is the width of the vertical family of `V ∖ K`, the
  survey's `W(f)`;
* **`parallel_vertical`** (node D.2.1): if families `G_i`, each consisting of curves of the vertical
  family and each supported in a region `Ω_i`, with the `Ω_i` pairwise disjoint, then
  `∑ W(G_i) ≤ W(vertical family)`; `parallel_levelWidth` is the form for `levelWidth`;
* **`extWidth_stacked_rectangles`**: the parallel law is an equality for stacked model rectangles:
  the widths of the strips `(x₀, x₁] × (y_i, y_{i+1}]` add up to that of the whole rectangle, so
  nothing is lost in the main term;
* **`levelWidth_ge_card_mul`**: semi-equidistribution gives the amplification without error: if
  each of the `q` families `G_i` has width at least `w`, the level has width at least `q w` (the
  alternative (I) of the Calibration Lemma of Dudko-Luo-Lyubich: `W^{+,ver}(J) ≥ K` for every
  level-`m` interval `J` gives `K_F ≥ K q_{m+1}`);
* **`amplifies_of_parallel_pieces`**: the assembly of the main term with the per-piece estimate:
  if the `p = p(k, n)` local vertical widths add up to at most `W_k` and each is at least
  `c (W_{k+n} - e)`, the tower amplifies with the factor `c` and the error `c e p`, linear in `p`.

What is not proved: that `levelWidth` of a quadratic-like level is the reciprocal of its modulus
(the duality of the vertical and the separating families), the lower bound `c (W_{k+n} - e)` for
the local vertical widths (nodes D.2.2 and D.2.3), and that the vertical rectangles of a
renormalization live in disjoint regions (a statement about the dynamics).
-/

namespace MLC.Research.WD1

open MeasureTheory ENNReal Set Finset

noncomputable section

/-- The family of `C¹` curves `γ : [0, 1] → ℂ` with `γ 0 ∈ K`, `γ 1 ∈ B` and `γ t ∈ A` for
`0 < t < 1`, each given by its length measure. -/
def verticalFamily (A K B : Set ℂ) : Set (Measure ℂ) :=
  {μ | ∃ γ : ℝ → ℂ, ContDiff ℝ 1 γ ∧ γ 0 ∈ K ∧ γ 1 ∈ B ∧ (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ A) ∧
    μ = loopMeasure γ}

/-- The degeneration `W(f)` of a level with filled set `K` and range domain `V` (survey (4.1)):
the extremal width of the curves joining `K` to the complement of `V` through `V ∖ K`. -/
def levelWidth (K V : Set ℂ) : ℝ≥0∞ := extWidth volume (verticalFamily (V \ K) K Vᶜ)

/-- **The parallel law for vertical rectangles** (node D.2.1). Families `G_i` of curves of the
vertical family, supported in pairwise disjoint measurable regions `Ω_i`, have total width at most
the width of the vertical family: parallel law plus monotonicity. -/
theorem parallel_vertical {ι : Type*} (s : Finset ι) {A K B : Set ℂ} {G : ι → Set (Measure ℂ)}
    {Ω : ι → Set ℂ} (hΩ : ∀ i ∈ s, MeasurableSet (Ω i))
    (hdisj : (s : Set ι).PairwiseDisjoint Ω) (hsub : ∀ i ∈ s, G i ⊆ verticalFamily A K B)
    (hsupp : ∀ i ∈ s, ∀ μ ∈ G i, μ (Ω i)ᶜ = 0) :
    ∑ i ∈ s, extWidth volume (G i) ≤ extWidth volume (verticalFamily A K B) :=
  (extWidth_parallel_finset s hΩ hdisj hsupp).trans
    (extWidth_mono (Set.iUnion₂_subset hsub))

/-- **`W(f) ≥ ∑ W(G_i)`**: the form of `parallel_vertical` for the degeneration of a level. -/
theorem parallel_levelWidth {ι : Type*} (s : Finset ι) {K V : Set ℂ} {G : ι → Set (Measure ℂ)}
    {Ω : ι → Set ℂ} (hΩ : ∀ i ∈ s, MeasurableSet (Ω i))
    (hdisj : (s : Set ι).PairwiseDisjoint Ω)
    (hsub : ∀ i ∈ s, G i ⊆ verticalFamily (V \ K) K Vᶜ)
    (hsupp : ∀ i ∈ s, ∀ μ ∈ G i, μ (Ω i)ᶜ = 0) :
    ∑ i ∈ s, extWidth volume (G i) ≤ levelWidth K V :=
  parallel_vertical s hΩ hdisj hsub hsupp

/-- **The parallel law is an equality for stacked rectangles.** For the strips
`(x₀, x₁] × (y_i, y_{i+1}]`, `i < m`, of the rectangle `(x₀, x₁] × (y₀, y_m]`, the widths of the
families of horizontal segments add up exactly to the width of the whole rectangle. -/
theorem extWidth_stacked_rectangles {x₀ x₁ : ℝ} (hx : x₀ < x₁) (y : ℕ → ℝ) (hy : StrictMono y)
    (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ range m, extWidth volume (horizFamily x₀ x₁ (y i) (y (i + 1))) =
      extWidth volume (horizFamily x₀ x₁ (y 0) (y m)) := by
  have hw : 0 < x₁ - x₀ := sub_pos.2 hx
  have hterm : ∀ i ∈ range m, extWidth volume (horizFamily x₀ x₁ (y i) (y (i + 1))) =
      ENNReal.ofReal ((y (i + 1) - y i) / (x₁ - x₀)) := fun i _ =>
    extWidth_horizFamily hx (hy (Nat.lt_succ_self i))
  rw [Finset.sum_congr rfl hterm,
    extWidth_horizFamily hx (hy (Nat.pos_of_ne_zero (by omega)) : y 0 < y m),
    ← ENNReal.ofReal_sum_of_nonneg fun i _ =>
      div_nonneg (sub_nonneg.2 (hy (Nat.lt_succ_self i)).le) hw.le]
  congr 1
  rw [← Finset.sum_div, Finset.sum_range_sub (fun i => y i) m]

/-- **Semi-equidistribution gives the amplification without error.** If each of the `s.card` families
`G_i` of the vertical family of the level, supported in pairwise disjoint regions, has extremal
width at least `w`, then `levelWidth K V ≥ s.card * w`. -/
theorem levelWidth_ge_card_mul {ι : Type*} (s : Finset ι) {K V : Set ℂ} {G : ι → Set (Measure ℂ)}
    {Ω : ι → Set ℂ} (hΩ : ∀ i ∈ s, MeasurableSet (Ω i))
    (hdisj : (s : Set ι).PairwiseDisjoint Ω)
    (hsub : ∀ i ∈ s, G i ⊆ verticalFamily (V \ K) K Vᶜ)
    (hsupp : ∀ i ∈ s, ∀ μ ∈ G i, μ (Ω i)ᶜ = 0) {w : ℝ≥0∞}
    (hw : ∀ i ∈ s, w ≤ extWidth volume (G i)) : (s.card : ℝ≥0∞) * w ≤ levelWidth K V :=
  calc (s.card : ℝ≥0∞) * w = ∑ _i ∈ s, w := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, extWidth volume (G i) := Finset.sum_le_sum hw
    _ ≤ levelWidth K V := parallel_levelWidth s hΩ hdisj hsub hsupp

/-- `p` equal strips of height `h` have width `p h / (x₁ - x₀)`: the main term `p · W`. -/
theorem extWidth_equal_strips {x₀ x₁ h : ℝ} (hx : x₀ < x₁) (hh : 0 < h) (p : ℕ) (hp : 1 ≤ p) :
    ∑ _i ∈ range p, extWidth volume (horizFamily x₀ x₁ 0 h) =
      extWidth volume (horizFamily x₀ x₁ 0 (p * h)) := by
  have hy : StrictMono (fun i : ℕ => (i : ℝ) * h) := fun a b hab => by
    have : (a : ℝ) < b := by exact_mod_cast hab
    show (a : ℝ) * h < (b : ℝ) * h
    exact mul_lt_mul_of_pos_right this hh
  have key : ∑ i ∈ range p, extWidth volume (horizFamily x₀ x₁ ((i : ℝ) * h)
        (((i + 1 : ℕ) : ℝ) * h)) =
      extWidth volume (horizFamily x₀ x₁ (((0 : ℕ) : ℝ) * h) ((p : ℝ) * h)) :=
    extWidth_stacked_rectangles hx (fun i : ℕ => (i : ℝ) * h) hy p hp
  have hstrip : ∀ i ∈ range p, extWidth volume (horizFamily x₀ x₁ ((i : ℝ) * h)
        (((i + 1 : ℕ) : ℝ) * h)) = extWidth volume (horizFamily x₀ x₁ 0 h) := fun i _ => by
    have hlt : (i : ℝ) * h < ((i + 1 : ℕ) : ℝ) * h := by
      push_cast
      nlinarith
    rw [extWidth_horizFamily hx hlt, extWidth_horizFamily hx hh]
    congr 1
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl hstrip] at key
  simpa using key

/-- **The main term and the per-piece estimate give an amplification linear in the period.** If the
`p = p(k, n)` local vertical widths `W_i` add up to at most `W_k` (the parallel law) and each is at
least `c (W_{k+n} - e)` (the estimate of the local weights, nodes D.2.2 and D.2.3), then
`c p W_{k+n} - c e p ≤ W_k`: the amplification with the factor `c` and an error linear in `p`. -/
theorem amplifies_of_parallel_pieces (T : WidthTower) {k n : ℕ} {c e : ℝ}
    (Wi : Fin (T.period k n) → ℝ) (hsum : ∑ i, Wi i ≤ T.width k)
    (hpiece : ∀ i, c * (T.width (k + n) - e) ≤ Wi i) :
    T.Amplifies c (fun p => c * e * p) k n := by
  unfold WidthTower.Amplifies
  have h1 : ∑ _i : Fin (T.period k n), c * (T.width (k + n) - e) ≤ ∑ i, Wi i :=
    Finset.sum_le_sum fun i _ => hpiece i
  have h2 : ∑ _i : Fin (T.period k n), c * (T.width (k + n) - e) =
      (T.period k n : ℝ) * (c * (T.width (k + n) - e)) := by simp
  nlinarith

end

end MLC.Research.WD1
