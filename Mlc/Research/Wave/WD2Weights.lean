import Mlc.Research.RecordArgument
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Sym.Sym2

/-!
# The vertical and the horizontal weight of a level

Dudko's §4.1 writes the total degeneration around the `p` little hulls of a level as
`W_tot = W_ver + W_hor`, with `W_ver` the vertical degeneration (curves between `∂V` and the
hulls) and `W_hor` the horizontal one (curves between two hulls), and claims
`W(f) ≥ W_ver ⪰ p W(f₁) − O_p(1)`. In the sources these are the weights of the canonical weighted arc
diagram (WAD) of the surface `V ∖ ⋃ K_j` (Dudko–Lyubich, arXiv:2309.02107, §4.2 and §4.4;
Kahn–Kapiamba–Lyubich, arXiv:2606.27272, Appendix A). This module proves what is arithmetic about
them.

* **The handshake identity** (`sum_inner_loc_eq`): the local weight of a boundary component counts
  the arcs adjacent to it with multiplicity two for a self-arc; summed over the inner
  components it is `W_ver + 2 W_hor`, and summed over all components it is twice the total weight.
  So the sum of the `p` local weights is not `W_tot = W_ver + W_hor`: the convention of the
  decomposition matters at the factor `2` in front of `W_hor`.
* **Definite proportion implies amplification** (`amplifies_of_definiteProportion`): the
  structure `LevelWeights` records the two inequalities that are theorems of the sources
  (`W(f_k) ≥ W_ver`, the parallel law, and `W_ver + W_hor ≥ p W(f_{k+n}) − A p`, the thick–thin
  decomposition with a linear error). If the vertical weight is at least the proportion `ε` of the
  total, the amplification holds with the constant `ε`. With the proportion at all pairs of levels
  it gives a priori bounds (`aPrioriBounds_of_definiteProportion`).
* **The unit-constant comparison** `W_ver ≥ W_tot − E` (`UnitComparison`, node D.1.5 of the tree of
  Lemma D) is a strictly stronger statement. It is incompatible with a rectangle that carries a
  `(1 − δ)`-part of the total weight once the total exceeds `E/(1 − δ)`
  (`tot_le_of_unit_and_periodic`): in the satellite case, where such periodic rectangles carry
  the degeneration that alternative (ii) absorbs, it would exclude alternative (ii). And it is
  independent of the structure and of Lemma D: `exists_levelWeights_not_unitComparison` gives a
  tower with the linear dichotomy and weights with the two structural inequalities for which
  neither the unit-constant comparison nor the definite proportion holds.

The weights are real numbers attached to pairs of levels; no curve family is defined here.
-/

namespace MLC.Research.WD2

open MLC.Research Finset

noncomputable section

/-! ### The handshake identity for local weights -/

section Handshake

variable {ι : Type*} [DecidableEq ι]

/-- The number of endpoints of the unordered arc `α` that lie on the boundary component `b`
(`2` for a self-arc at `b`). -/
def endpointCount (b : ι) : Sym2 ι → ℕ :=
  Sym2.lift ⟨fun x y => (if x = b then 1 else 0) + (if y = b then 1 else 0), fun x y => by
    simp only [add_comm]⟩

lemma endpointCount_mk (b x y : ι) :
    endpointCount b s(x, y) = (if x = b then 1 else 0) + (if y = b then 1 else 0) := rfl

/-- A weighted arc diagram on a finite surface with boundary components `ι`: a finite set of arcs
(unordered pairs of boundary components, a self-arc being a diagonal pair) with weights. -/
structure ArcDiagram (ι : Type*) where
  arcs : Finset (Sym2 ι)
  weight : Sym2 ι → ℝ

variable [Fintype ι]

/-- The local weight of the boundary component `b`: the weights of the arcs adjacent to it, the
weight of a self-arc counted twice. -/
def ArcDiagram.loc (D : ArcDiagram ι) (b : ι) : ℝ :=
  ∑ α ∈ D.arcs, (endpointCount b α : ℝ) * D.weight α

/-- The total weight (the norm) of the diagram. -/
def ArcDiagram.total (D : ArcDiagram ι) : ℝ := ∑ α ∈ D.arcs, D.weight α

/-- Every arc has two endpoints. -/
lemma sum_endpointCount (α : Sym2 ι) : ∑ b : ι, (endpointCount b α : ℝ) = 2 := by
  induction α using Sym2.ind with
  | _ x y =>
    simp only [endpointCount_mk, Nat.cast_add, Finset.sum_add_distrib]
    simp
    norm_num

/-- **The handshake identity** `∑_J 𝔸_J = 2 𝔸` for local weights: the local weights of all the
boundary components add up to twice the total weight. -/
theorem sum_loc_eq_two_mul_total (D : ArcDiagram ι) : ∑ b : ι, D.loc b = 2 * D.total := by
  unfold ArcDiagram.loc ArcDiagram.total
  rw [Finset.sum_comm]
  have : ∀ α ∈ D.arcs, ∑ b : ι, (endpointCount b α : ℝ) * D.weight α = 2 * D.weight α := by
    intro α _
    rw [← Finset.sum_mul, sum_endpointCount]
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]

end Handshake

section VerHor

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The surface `V ∖ ⋃_{i ∈ ι} K_i` has the boundary components `none` (the outer boundary `∂V`)
and `some i` (the hull `K_i`). -/
abbrev Boundary (ι : Type*) := Option ι

/-- The vertical weight: arcs between `∂V` and a hull. -/
def verWeight (D : ArcDiagram (Boundary ι)) : ℝ :=
  ∑ α ∈ D.arcs.filter (fun α => endpointCount none α = 1), D.weight α

/-- The horizontal weight: arcs between two hulls (or from a hull to itself). -/
def horWeight (D : ArcDiagram (Boundary ι)) : ℝ :=
  ∑ α ∈ D.arcs.filter (fun α => endpointCount none α = 0), D.weight α

/-- The weight of the arcs from `∂V` to itself. -/
def outerWeight (D : ArcDiagram (Boundary ι)) : ℝ :=
  ∑ α ∈ D.arcs.filter (fun α => endpointCount none α = 2), D.weight α

omit [Fintype ι] in
lemma endpointCount_none_le (α : Sym2 (Boundary ι)) : endpointCount none α ≤ 2 := by
  induction α using Sym2.ind with
  | _ x y =>
    rw [endpointCount_mk]
    split_ifs <;> omega

/-- **The local weights of the hulls add up to `W_ver + 2 W_hor`.** The `p` local weights of the
little hulls count a vertical arc once and a horizontal arc (a self-arc included) twice; the
arcs from `∂V` to itself are adjacent to no hull. -/
theorem sum_inner_loc_eq (D : ArcDiagram (Boundary ι)) :
    ∑ i : ι, D.loc (some i) = verWeight D + 2 * horWeight D := by
  have hsum : ∑ b : Boundary ι, D.loc b = D.loc none + ∑ i : ι, D.loc (some i) := by
    rw [Fintype.sum_option]
  have hout : D.loc none = verWeight D + 2 * outerWeight D := by
    unfold ArcDiagram.loc verWeight outerWeight
    have : ∀ α ∈ D.arcs, (endpointCount none α : ℝ) * D.weight α =
        (if endpointCount none α = 1 then D.weight α else 0) +
          2 * (if endpointCount none α = 2 then D.weight α else 0) := by
      intro α _
      have h2 := endpointCount_none_le α
      interval_cases h : endpointCount none α <;> simp
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_filter,
      Finset.sum_filter]
  have htot : D.total = verWeight D + horWeight D + outerWeight D := by
    unfold ArcDiagram.total verWeight horWeight outerWeight
    have : ∀ α ∈ D.arcs, D.weight α =
        (if endpointCount none α = 1 then D.weight α else 0) +
          (if endpointCount none α = 0 then D.weight α else 0) +
          (if endpointCount none α = 2 then D.weight α else 0) := by
      intro α _
      have h2 := endpointCount_none_le α
      interval_cases h : endpointCount none α <;> simp
    conv_lhs => rw [Finset.sum_congr rfl this]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_filter]
  have := sum_loc_eq_two_mul_total D
  rw [hsum, hout, htot] at this
  linarith

end VerHor

/-! ### The weights of a tower and the comparisons -/

/-- **The weights of the levels of a tower.** For a pair of levels `k`, `k + n` with period
`p = period k n`, `ver k n` and `hor k n` are the vertical and the horizontal weight of the
canonical diagram of the level `k` around the `p` hulls of the level `k + n`. The two inequalities
are theorems of the sources: the vertical rectangles are disjoint families of curves from `∂V` to the
hulls, so `W(f_k) ≥ W_ver` (the parallel law), and the thick–thin decomposition with a linear error
gives `W_ver + W_hor ≥ p W(f_{k+n}) − A p`. -/
structure LevelWeights (T : WidthTower) where
  ver : ℕ → ℕ → ℝ
  hor : ℕ → ℕ → ℝ
  ver_nonneg : ∀ k n, 0 ≤ ver k n
  hor_nonneg : ∀ k n, 0 ≤ hor k n
  ver_le : ∀ k n, ver k n ≤ T.width k
  tot_ge : ∃ A : ℝ, 0 ≤ A ∧ ∀ k n,
    (T.period k n : ℝ) * T.width (k + n) ≤ ver k n + hor k n + A * (T.period k n : ℝ)

variable {T : WidthTower}

/-- **A definite proportion of vertical weight** (the claim `W_ver ⪰ W_tot` of Kahn's theorem):
the vertical weight is at least the proportion `ε` of the total weight. -/
def DefiniteProportion (L : LevelWeights T) (ε : ℝ) : Prop :=
  ∀ k n, ε * (L.ver k n + L.hor k n) ≤ L.ver k n

/-- **The unit-constant comparison** `W_ver ≥ W_tot − E(p)`: the horizontal weight is at most an
error that depends on the period only. -/
def UnitComparison (L : LevelWeights T) (E : ℕ → ℝ) : Prop :=
  ∀ k n, L.ver k n + L.hor k n - E (T.period k n) ≤ L.ver k n

/-- **A definite proportion gives the amplification** with the constant `ε` and the error
`ε A p`. -/
theorem amplifies_of_definiteProportion (L : LevelWeights T) {ε : ℝ} (hε : 0 < ε)
    (h : DefiniteProportion L ε) : ∃ A : ℝ, 0 ≤ A ∧ ∀ k n, T.Amplifies ε (fun p => A * p) k n := by
  obtain ⟨A, hA, hA'⟩ := L.tot_ge
  refine ⟨ε * A, mul_nonneg hε.le hA, fun k n => ?_⟩
  unfold WidthTower.Amplifies
  simp only
  have h1 := h k n
  have h2 := L.ver_le k n
  have h3 := hA' k n
  nlinarith

/-- **A definite proportion at all pairs of levels gives a priori bounds.** The amplification with
a constant `ε` and a linear error at every pair of levels bounds the degeneration: no jump
alternative is needed. -/
theorem aPrioriBounds_of_definiteProportion (L : LevelWeights T) {ε : ℝ} (hε : 0 < ε)
    (h : DefiniteProportion L ε) : T.APrioriBounds := by
  obtain ⟨A, -, hamp⟩ := amplifies_of_definiteProportion L hε h
  obtain ⟨n₀, -, hn₀⟩ := WidthTower.exists_two_le_mul_two_pow hε
  refine WidthTower.bounded_of_two_mul_le T.width n₀ (2 * A / ε) fun k => ?_
  have := T.two_mul_le_of_amplifies hn₀ (hamp k n₀)
  linarith

/-- **The unit-constant comparison gives the amplification with the constant `1`** and the error
`A p + E(p)`. -/
theorem amplifies_of_unitComparison (L : LevelWeights T) {E : ℕ → ℝ} (h : UnitComparison L E) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k n,
      T.Amplifies 1 (fun p => A * p + E (T.period k n)) k n := by
  obtain ⟨A, hA, hA'⟩ := L.tot_ge
  refine ⟨A, hA, fun k n => ?_⟩
  unfold WidthTower.Amplifies
  simp only
  have h1 := h k n
  have h2 := L.ver_le k n
  have h3 := hA' k n
  nlinarith

/-- **The unit-constant comparison excludes wide periodic rectangles.** If the horizontal weight
at a pair of levels carries at least the part `1 − δ` of the total weight (a periodic rectangle
that carries most of the degeneration), the unit-constant comparison with the error `E` bounds the
total weight by `E / (1 − δ)`. So at the satellite levels where the invariant rectangle `G` of
Figure 13 carries most of `W_tot` and `W_tot` is large, the unit-constant comparison fails. -/
theorem tot_le_of_unit_and_periodic {v h E δ : ℝ} (hδ : δ < 1) (hv : v + h - E ≤ v)
    (hper : (1 - δ) * (v + h) ≤ h) : v + h ≤ E / (1 - δ) := by
  have h1 : 0 < 1 - δ := by linarith
  rw [le_div_iff₀ h1]
  nlinarith

/-- **The tower of widths `(k + 1)!` with relative period `2`** has the linear dichotomy: the
degeneration jumps by the factor `k + 2` at the level `k`, and the finitely many levels below the
threshold are absorbed by the error. -/
def facTwo : WidthTower where
  rel := fun _ => 2
  two_le := fun _ => le_rfl
  kind := fun _ => LevelKind.satellite
  width := fun k => ((k + 1).factorial : ℝ)
  width_pos := fun k => by exact_mod_cast Nat.factorial_pos (k + 1)

theorem facTwo_linearDichotomy : facTwo.LinearDichotomy := by
  intro C _
  obtain ⟨N, hN⟩ := exists_nat_ge C
  set W : ℝ := ∑ m ∈ range N, facTwo.width m with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun m _ => (facTwo.width_pos m).le
  refine ⟨1 / (W + 1), by positivity, 1, zero_le_one, fun k n => ?_⟩
  by_cases hkn : k + n < N
  · left
    have hw : facTwo.width (k + n) ≤ W :=
      Finset.single_le_sum (f := fun m => facTwo.width m)
        (fun m _ => (facTwo.width_pos m).le) (Finset.mem_range.mpr hkn)
    have hc : 1 / (W + 1) * facTwo.width (k + n) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    have hp : (0 : ℝ) ≤ (facTwo.period k n : ℝ) := Nat.cast_nonneg _
    have hwk := facTwo.width_pos k
    unfold WidthTower.Amplifies
    nlinarith [mul_le_mul_of_nonneg_left hc hp]
  · right
    have hm : C ≤ ((k + n : ℕ) : ℝ) + 2 := by
      have : (N : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast not_lt.mp hkn
      linarith
    unfold WidthTower.Jumps
    show C * (((k + n + 1).factorial : ℕ) : ℝ) ≤ (((k + n + 1 + 1).factorial : ℕ) : ℝ)
    have e : (k + n + 1 + 1).factorial = (k + n + 2) * (k + n + 1).factorial :=
      Nat.factorial_succ (k + n + 1)
    rw [e]
    push_cast
    have hpos : (0 : ℝ) < (((k + n + 1).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    have hm' : C ≤ (k : ℝ) + n + 2 := by push_cast at hm; linarith
    exact mul_le_mul_of_nonneg_right hm' hpos.le

/-- The period of the pair `(k, 1)` of the tower `facTwo` is `2`. -/
lemma facTwo_period_one (k : ℕ) : facTwo.period k 1 = 2 := by
  simp [WidthTower.period, facTwo]

/-- **The weights that put all the degeneration on the horizontal arcs.** Vertical weight `0`,
horizontal weight `p W_{k+n}`: they satisfy the two structural inequalities with `A = 0`. -/
def horizontalWeights : LevelWeights facTwo where
  ver := fun _ _ => 0
  hor := fun k n => (facTwo.period k n : ℝ) * facTwo.width (k + n)
  ver_nonneg := fun _ _ => le_rfl
  hor_nonneg := fun k n => by
    have := facTwo.width_pos (k + n)
    positivity
  ver_le := fun k _ => (facTwo.width_pos k).le
  tot_ge := ⟨0, le_rfl, fun k n => by simp⟩

/-- **The unit-constant comparison is independent of the structure and of Lemma D.** There is a
tower with the linear dichotomy, and weights with `W(f_k) ≥ W_ver` and
`W_ver + W_hor ≥ p W(f_{k+n}) − A p`, for which no error `E(p)` makes the unit-constant
comparison hold (and the definite proportion fails for every `ε > 0`). The model has no a priori
bounds, and the dichotomy holds through the jump alternative: the structure that the sources prove
and Lemma D do not imply `W_ver ≥ W_tot − E`. -/
theorem exists_levelWeights_not_unitComparison :
    ∃ (T : WidthTower) (L : LevelWeights T), T.LinearDichotomy ∧
      (∀ E : ℕ → ℝ, ¬ UnitComparison L E) ∧ (∀ ε : ℝ, 0 < ε → ¬ DefiniteProportion L ε) := by
  refine ⟨facTwo, horizontalWeights, facTwo_linearDichotomy, fun E hE => ?_, fun ε hε hD => ?_⟩
  · -- at the pairs `(k, 1)` the period is `2` and the horizontal weight is `2 (k + 2)!`
    obtain ⟨k, hk⟩ := exists_nat_gt (E 2)
    have h1 := hE k 1
    rw [facTwo_period_one] at h1
    have h2 : (2 : ℝ) * ((k + 1 + 1).factorial : ℝ) ≤ E 2 := by
      have e : (facTwo.period k 1 : ℝ) * facTwo.width (k + 1) =
          (2 : ℝ) * ((k + 1 + 1).factorial : ℝ) := by
        rw [facTwo_period_one]
        simp [facTwo]
      simp only [horizontalWeights] at h1
      rw [e] at h1
      linarith
    have h3 : (k : ℝ) + 1 ≤ ((k + 1 + 1).factorial : ℝ) := by
      have : k + 1 ≤ (k + 1 + 1).factorial :=
        (Nat.le_succ (k + 1)).trans (Nat.self_le_factorial _)
      exact_mod_cast this
    linarith
  · -- the vertical weight is `0` while the total is positive
    have h1 := hD 0 1
    simp only [horizontalWeights] at h1
    have h2 : 0 < (facTwo.period 0 1 : ℝ) * facTwo.width (0 + 1) := by
      have := facTwo.width_pos (0 + 1)
      have hp : (0 : ℝ) < facTwo.period 0 1 := by
        rw [facTwo_period_one]; norm_num
      positivity
    nlinarith

/-! ### Equidistribution is the amplification -/

/-- **Equidistribution of the degeneration among the `p` petals.** The width of one petal of the
level `k + n` is at most `C₁ (W_k / p + A₁)`: the degeneration `W_k` of the level is shared among
the `p` petals with an absolute additive error `A₁` per petal. For a ql map `g` with a bounded-type
Siegel disk and `W_k = W(Y ∖ Z̄_g)`, `p = q_{n+1}`, this is the theorem
`W⁺₃(I) = O(K_g / q_{n+1} + 1)` of Dudko–Lyubich (arXiv:2210.09280). -/
def Equidistributes (T : WidthTower) (C₁ A₁ : ℝ) (k n : ℕ) : Prop :=
  T.width (k + n) ≤ C₁ * (T.width k / (T.period k n : ℝ) + A₁)

/-- **Equidistribution is the amplification of Lemma D**, with the constant `c = 1 / C₁` and the
error `A₁ p` linear in the period: `W_{k+n} ≤ C₁ (W_k / p + A₁)` iff
`(1/C₁) p W_{k+n} − A₁ p ≤ W_k`. In the neutral theory the sum of the `p` additive errors `A₁` is
the linear error of Lemma D. -/
theorem equidistributes_iff_amplifies (T : WidthTower) {C₁ : ℝ} (hC₁ : 0 < C₁) (A₁ : ℝ)
    (k n : ℕ) : Equidistributes T C₁ A₁ k n ↔ T.Amplifies (1 / C₁) (fun p => A₁ * p) k n := by
  have hp1 : 1 ≤ T.period k n :=
    (Nat.one_le_two_pow).trans (T.two_pow_le_period k n)
  have hp : (0 : ℝ) < (T.period k n : ℝ) := by exact_mod_cast hp1
  unfold Equidistributes WidthTower.Amplifies
  simp only
  have e1 : T.width k / (T.period k n : ℝ) + A₁ = (T.width k + A₁ * T.period k n) / T.period k n := by
    field_simp
  have e2 : 1 / C₁ * (T.period k n : ℝ) * T.width (k + n) =
      ((T.period k n : ℝ) * T.width (k + n)) / C₁ := by ring
  rw [e1, ← mul_div_assoc, le_div_iff₀ hp, e2, sub_le_iff_le_add, div_le_iff₀ hC₁]
  constructor <;> intro h <;> nlinarith [h]

/-- **Lemma D is equidistribution up to jumps.** The linear dichotomy holds exactly when for
every `C` there are `C₁ > 0` and `A₁ ≥ 0` such that at every pair of levels the width of one petal
of the level `k + n` is at most `C₁ (W_k/p + A₁)`, or the degeneration jumps by `C`. -/
theorem linearDichotomy_iff_equidistributes (T : WidthTower) :
    T.LinearDichotomy ↔ ∀ C : ℝ, 0 < C → ∃ C₁ A₁ : ℝ, 0 < C₁ ∧ 0 ≤ A₁ ∧ ∀ k n,
      Equidistributes T C₁ A₁ k n ∨ T.Jumps C (k + n) := by
  constructor
  · intro h C hC
    obtain ⟨c, hc, A, hA, hamp⟩ := h C hC
    refine ⟨1 / c, A, by positivity, hA, fun k n => ?_⟩
    rcases hamp k n with h1 | h1
    · left
      refine (equidistributes_iff_amplifies T (one_div_pos.2 hc) A k n).2 ?_
      rw [one_div_one_div]
      exact h1
    · exact Or.inr h1
  · intro h C hC
    obtain ⟨C₁, A₁, hC₁, hA₁, hh⟩ := h C hC
    refine ⟨1 / C₁, by positivity, A₁, hA₁, fun k n => ?_⟩
    rcases hh k n with h1 | h1
    · exact Or.inl ((equidistributes_iff_amplifies T hC₁ A₁ k n).1 h1)
    · exact Or.inr h1

end

end MLC.Research.WD2
