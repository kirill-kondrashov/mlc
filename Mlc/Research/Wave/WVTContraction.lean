import Mlc.Research.RecordArgument
import Mlc.Research.Problem44
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The contraction model of the virtual levels: a non-autonomous operator on partial domains

`Mlc/Research/ContractionModel.lean` proves the arithmetic of the published exponential bound
(Dudko–Lyubich, arXiv:2309.02107, Proposition 2.7) for one renormalization operator `R : X → X` on
one pseudo-metric space.  The virtual levels of Problem 4.4 do not fit that frame in two ways, and
this module supplies the frame that they do fit.

* The space of the virtual levels changes with the level: a virtual level is a generalized
  quadratic-like map marked by the critical orbit up to a number of returns, and the marked set
  of the next level is not the marked set of the level.  The operator is a sequence of maps
  `R k : X k → X (k+1)` between different spaces (the pull-back to the next marking followed by
  the map that forgets marked points), each of which is non-expanding (`lipschitzOnWith_comp_one`).
* The operator is defined on a domain `S k ⊆ X k` only (the leaf of hybrid classes on which the
  virtual levels exist), and a Lipschitz estimate is available only there.

What is proved.

* `comp`, `dist_comp_comp_le`, `dist_comp_le_sum`: the composite of the first `n` steps is
  non-expanding on the domain, and a model orbit `a k` that the steps move by at most `δ k` stays
  within `∑ δ k` of the actual orbit (the orbit escapes at most linearly).
* `width_comp_le`, `VirtualContractionModel.width_le`: with a width `W k` that is quasi-invariant,
  `W x ≤ e^{2 dist x y} W y`, the widths along the actual orbit satisfy
  `W_n ≤ e^{2 d₀} w₀ (e^{2δ})^n`, where `d₀` is the initial distance of the actual orbit to the model
  orbit.
* `VirtualContractionModel.expGrowth`: the exponential bound `WidthTower.ExpGrowth` of the virtual
  tower, the form of Lemma VT1 that the recursion consumes
  (`WidthTower.aPrioriBounds_of_expGrowth`).  `Geometry.virtualTeichmuller_of_models` derives
  `Geometry.VirtualTeichmuller` from a model for every virtual tower of bounded periods.
* `dist_comp_le_geometric`, `width_comp_le_of_contraction`: a strict contraction (the strong Schwarz
  lemma, which is a consequence of a priori bounds by Avila–Lyubich and so cannot be an input here)
  bounds the widths, not only their growth.
* `exists_model_of_bounded`: the model is satisfiable (a tower with bounded widths has the trivial
  model), so the hypotheses of `VirtualContractionModel` are consistent.

What is not proved: that the spaces `X k` are the leaves of virtual hybrid classes with a complex
structure, that the steps are holomorphic for it (so that the weak Schwarz lemma gives the Lipschitz
estimate), that the width is quasi-invariant for the Kobayashi metric (Royden, Kerckhoff), and that
the displacement of a model orbit of bounded period is bounded (compactness).  Each is a leaf of
the tree below `TC.3.2.2`; none is available for virtual levels.  Nothing here defines a modulus.
-/

namespace MLC.Research.WVT

open Finset Set

noncomputable section

section Escape

variable {X : ℕ → Type*}

/-- The composite of the first `n` steps `R 0, …, R (n-1)` of a sequence of maps between the spaces
`X 0, X 1, …` of virtual levels. -/
def comp (R : ∀ k, X k → X (k + 1)) : ∀ n : ℕ, X 0 → X n
  | 0 => id
  | n + 1 => fun x => R n (comp R n x)

theorem comp_zero (R : ∀ k, X k → X (k + 1)) (x : X 0) : comp R 0 x = x := rfl

theorem comp_succ (R : ∀ k, X k → X (k + 1)) (n : ℕ) (x : X 0) :
    comp R (n + 1) x = R n (comp R n x) := rfl

/-- The composite of the steps maps the domain of the first level into the domain of the `n`-th. -/
theorem comp_mem {R : ∀ k, X k → X (k + 1)} {S : ∀ k, Set (X k)}
    (hmaps : ∀ k, MapsTo (R k) (S k) (S (k + 1))) {x : X 0} (hx : x ∈ S 0) (n : ℕ) :
    comp R n x ∈ S n := by
  induction n with
  | zero => exact hx
  | succ n ih => exact hmaps n ih

variable [∀ k, PseudoMetricSpace (X k)]

/-- **Non-expansion of the composite.** If every step is `1`-Lipschitz on its domain, so is the
composite of the first `n` steps. -/
theorem dist_comp_comp_le {R : ∀ k, X k → X (k + 1)} {S : ∀ k, Set (X k)}
    (hmaps : ∀ k, MapsTo (R k) (S k) (S (k + 1))) (hlip : ∀ k, LipschitzOnWith 1 (R k) (S k))
    {x y : X 0} (hx : x ∈ S 0) (hy : y ∈ S 0) (n : ℕ) :
    dist (comp R n x) (comp R n y) ≤ dist x y := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h1 := (hlip n).dist_le_mul _ (comp_mem hmaps hx n) _ (comp_mem hmaps hy n)
    rw [comp_succ, comp_succ]
    simp only [NNReal.coe_one, one_mul] at h1
    exact h1.trans ih

/-- **Linear escape.** A model orbit `a k` in the domains that the steps move by at most `δ k` stays
within `∑ δ k` of the orbit of `a 0`. -/
theorem dist_comp_le_sum {R : ∀ k, X k → X (k + 1)} {S : ∀ k, Set (X k)}
    (hmaps : ∀ k, MapsTo (R k) (S k) (S (k + 1))) (hlip : ∀ k, LipschitzOnWith 1 (R k) (S k))
    {a : ∀ k, X k} (ha : ∀ k, a k ∈ S k) {δ : ℕ → ℝ}
    (hδ : ∀ k, dist (R k (a k)) (a (k + 1)) ≤ δ k) (n : ℕ) :
    dist (comp R n (a 0)) (a n) ≤ ∑ k ∈ range n, δ k := by
  induction n with
  | zero => simp [comp]
  | succ n ih =>
    rw [comp_succ, Finset.sum_range_succ]
    have hx : comp R n (a 0) ∈ S n := comp_mem hmaps (ha 0) n
    have h1 : dist (R n (comp R n (a 0))) (R n (a n)) ≤ dist (comp R n (a 0)) (a n) := by
      simpa using (hlip n).dist_le_mul _ hx _ (ha n)
    have h2 := dist_triangle (R n (comp R n (a 0))) (R n (a n)) (a (n + 1))
    linarith [hδ n]

/-- **The distance of the actual orbit to the model orbit.** The orbit of `x` with `dist x (a 0) ≤ d₀`
stays within `d₀ + n δ` of the model orbit at the level `n`, when the steps move the model orbit by
at most `δ`. -/
theorem dist_orbit_le {R : ∀ k, X k → X (k + 1)} {S : ∀ k, Set (X k)}
    (hmaps : ∀ k, MapsTo (R k) (S k) (S (k + 1))) (hlip : ∀ k, LipschitzOnWith 1 (R k) (S k))
    {a : ∀ k, X k} (ha : ∀ k, a k ∈ S k) {δ : ℝ}
    (hδ : ∀ k, dist (R k (a k)) (a (k + 1)) ≤ δ) {x : X 0} (hx : x ∈ S 0) {d₀ : ℝ}
    (hd₀ : dist x (a 0) ≤ d₀) (n : ℕ) : dist (comp R n x) (a n) ≤ d₀ + n * δ := by
  have h1 := dist_comp_comp_le hmaps hlip hx (ha 0) n
  have h2 := dist_comp_le_sum hmaps hlip ha (δ := fun _ => δ) hδ n
  have h3 := dist_triangle (comp R n x) (comp R n (a 0)) (a n)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  linarith

/-- **Exponential growth of the width along the orbit.** If the width is quasi-invariant on the
domains, `W k x ≤ e^{2 dist x y} W k y`, and the model orbit has widths at most `w₀`, the width of
the actual orbit satisfies `W n ≤ e^{2 d₀} w₀ (e^{2δ})^n`. -/
theorem width_comp_le {R : ∀ k, X k → X (k + 1)} {S : ∀ k, Set (X k)}
    (hmaps : ∀ k, MapsTo (R k) (S k) (S (k + 1))) (hlip : ∀ k, LipschitzOnWith 1 (R k) (S k))
    {a : ∀ k, X k} (ha : ∀ k, a k ∈ S k) {δ : ℝ}
    (hδ : ∀ k, dist (R k (a k)) (a (k + 1)) ≤ δ) {x : X 0} (hx : x ∈ S 0) {d₀ : ℝ}
    (hd₀ : dist x (a 0) ≤ d₀) (W : ∀ k, X k → ℝ) (hW0 : ∀ k z, 0 ≤ W k z)
    (hW : ∀ k, ∀ z ∈ S k, ∀ y ∈ S k, W k z ≤ Real.exp (2 * dist z y) * W k y) {w₀ : ℝ}
    (hw : ∀ k, W k (a k) ≤ w₀) (n : ℕ) :
    W n (comp R n x) ≤ Real.exp (2 * d₀) * w₀ * Real.exp (2 * δ) ^ n := by
  have hd := dist_orbit_le hmaps hlip ha hδ hx hd₀ n
  have hw0 : 0 ≤ w₀ := (hW0 0 (a 0)).trans (hw 0)
  calc W n (comp R n x) ≤ Real.exp (2 * dist (comp R n x) (a n)) * W n (a n) :=
        hW n _ (comp_mem hmaps hx n) _ (ha n)
    _ ≤ Real.exp (2 * (d₀ + n * δ)) * w₀ := by
        gcongr
        · exact hW0 n _
        · exact hw n
    _ = Real.exp (2 * d₀) * w₀ * Real.exp (2 * δ) ^ n := by
        rw [mul_add, Real.exp_add, ← Real.exp_nat_mul]
        ring_nf

/-- **A strict contraction keeps the orbit within a bounded distance of the model.** If every step is
`ℓ`-Lipschitz on its domain with `ℓ < 1`, the orbit of `a 0` stays within `δ / (1 - ℓ)` of the model
orbit at every level. -/
theorem dist_comp_le_geometric {R : ∀ k, X k → X (k + 1)} {S : ∀ k, Set (X k)}
    (hmaps : ∀ k, MapsTo (R k) (S k) (S (k + 1))) {ℓ : NNReal} (hℓ : ℓ < 1)
    (hlip : ∀ k, LipschitzOnWith ℓ (R k) (S k)) {a : ∀ k, X k} (ha : ∀ k, a k ∈ S k) {δ : ℝ}
    (hδ : ∀ k, dist (R k (a k)) (a (k + 1)) ≤ δ) (n : ℕ) :
    dist (comp R n (a 0)) (a n) ≤ δ / (1 - ℓ) := by
  have hℓ' : (ℓ : ℝ) < 1 := by exact_mod_cast hℓ
  have hpos : 0 < 1 - (ℓ : ℝ) := by linarith
  have hδ0 : 0 ≤ δ := (dist_nonneg).trans (hδ 0)
  induction n with
  | zero =>
    simp only [comp, id_eq, dist_self]
    exact div_nonneg hδ0 hpos.le
  | succ n ih =>
    rw [comp_succ]
    have hx : comp R n (a 0) ∈ S n := comp_mem hmaps (ha 0) n
    have h1 : dist (R n (comp R n (a 0))) (R n (a n)) ≤ ℓ * dist (comp R n (a 0)) (a n) :=
      (hlip n).dist_le_mul _ hx _ (ha n)
    have h2 := dist_triangle (R n (comp R n (a 0))) (R n (a n)) (a (n + 1))
    have h3 : (ℓ : ℝ) * dist (comp R n (a 0)) (a n) ≤ ℓ * (δ / (1 - ℓ)) :=
      mul_le_mul_of_nonneg_left ih ℓ.2
    have hne : (1 - (ℓ : ℝ)) ≠ 0 := hpos.ne'
    have h4 : (ℓ : ℝ) * (δ / (1 - ℓ)) + δ = δ / (1 - ℓ) := by
      field_simp
      ring
    linarith [hδ n]

/-- **Strict contraction bounds the widths.** With the hypotheses of `width_comp_le` and a
contraction factor `ℓ < 1` in place of the weak Schwarz lemma, the widths of the orbit of `a 0` are
bounded by `e^{2 δ / (1 - ℓ)} w₀`. -/
theorem width_comp_le_of_contraction {R : ∀ k, X k → X (k + 1)} {S : ∀ k, Set (X k)}
    (hmaps : ∀ k, MapsTo (R k) (S k) (S (k + 1))) {ℓ : NNReal} (hℓ : ℓ < 1)
    (hlip : ∀ k, LipschitzOnWith ℓ (R k) (S k)) {a : ∀ k, X k} (ha : ∀ k, a k ∈ S k) {δ : ℝ}
    (hδ : ∀ k, dist (R k (a k)) (a (k + 1)) ≤ δ) (W : ∀ k, X k → ℝ) (hW0 : ∀ k z, 0 ≤ W k z)
    (hW : ∀ k, ∀ z ∈ S k, ∀ y ∈ S k, W k z ≤ Real.exp (2 * dist z y) * W k y) {w₀ : ℝ}
    (hw : ∀ k, W k (a k) ≤ w₀) (n : ℕ) :
    W n (comp R n (a 0)) ≤ Real.exp (2 * (δ / (1 - ℓ))) * w₀ := by
  have hd := dist_comp_le_geometric hmaps hℓ hlip ha hδ n
  have hw0 : 0 ≤ w₀ := (hW0 0 (a 0)).trans (hw 0)
  calc W n (comp R n (a 0)) ≤ Real.exp (2 * dist (comp R n (a 0)) (a n)) * W n (a n) :=
        hW n _ (comp_mem hmaps (ha 0) n) _ (ha n)
    _ ≤ Real.exp (2 * (δ / (1 - ℓ))) * w₀ := by
        gcongr
        · exact hW0 n _
        · exact hw n

/-- **A step that forgets marked points after a pull-back is non-expanding.** The virtual
renormalization step is the pull-back to the next marking followed by the forgetful map; if both are
`1`-Lipschitz on their domains (the pull-back is holomorphic, and forgetting marked points is
holomorphic, hence non-expanding for the Kobayashi metric), so is the composite. -/
theorem lipschitzOnWith_comp_one {α β γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {σ : α → β} {π : β → γ} {s : Set α} {t : Set β}
    (hπ : LipschitzOnWith 1 π t) (hσ : LipschitzOnWith 1 σ s) (hmaps : MapsTo σ s t) :
    LipschitzOnWith 1 (π ∘ σ) s := by
  simpa using hπ.comp hσ hmaps

end Escape

/-! ### The model for a virtual tower -/

/-- **The virtual contraction model of a virtual tower `T`.** The level `k` of the tower is a point of
a pseudo-metric space `X k` (a leaf of virtual hybrid classes, with its Kobayashi metric), the
domain `S k ⊆ X k` is the part of the leaf where the virtual levels exist, the steps `R k` are
non-expanding on the domains, the width `W k` is non-negative and quasi-invariant on the domains, the
width of the tower is the width along the actual orbit of `x₀`, and a model orbit `a k` of bounded
width `w₀` is moved by the steps by at most `δ` (compactness of the types of bounded relative period)
and starts within `d₀` of `x₀`. -/
structure VirtualContractionModel (T : WidthTower) where
  X : ℕ → Type
  [metric : ∀ k, PseudoMetricSpace (X k)]
  S : ∀ k, Set (X k)
  R : ∀ k, X k → X (k + 1)
  maps : ∀ k, MapsTo (R k) (S k) (S (k + 1))
  lip : ∀ k, LipschitzOnWith 1 (R k) (S k)
  W : ∀ k, X k → ℝ
  W_nonneg : ∀ k z, 0 ≤ W k z
  quasi : ∀ k, ∀ z ∈ S k, ∀ y ∈ S k, W k z ≤ Real.exp (2 * dist z y) * W k y
  x₀ : X 0
  x₀_mem : x₀ ∈ S 0
  width_eq : ∀ n, T.width n = W n (comp R n x₀)
  a : ∀ k, X k
  a_mem : ∀ k, a k ∈ S k
  δ : ℝ
  disp : ∀ k, dist (R k (a k)) (a (k + 1)) ≤ δ
  d₀ : ℝ
  init : dist x₀ (a 0) ≤ d₀
  w₀ : ℝ
  width_a : ∀ k, W k (a k) ≤ w₀

attribute [instance] VirtualContractionModel.metric

namespace VirtualContractionModel

variable {T : WidthTower}

/-- The widths of the virtual tower satisfy `W_n ≤ e^{2 d₀} w₀ (e^{2δ})^n`. -/
theorem width_le (M : VirtualContractionModel T) (n : ℕ) :
    T.width n ≤ Real.exp (2 * M.d₀) * M.w₀ * Real.exp (2 * M.δ) ^ n := by
  rw [M.width_eq n]
  exact width_comp_le M.maps M.lip M.a_mem M.disp M.x₀_mem M.init M.W M.W_nonneg M.quasi
    M.width_a n

/-- **Lemma VT1 from the model: the exponential bound.** -/
theorem expGrowth (M : VirtualContractionModel T) : T.ExpGrowth :=
  ⟨Real.exp (2 * M.d₀) * M.w₀, Real.exp (2 * M.δ), Real.exp_pos _, M.width_le⟩

/-- **A priori bounds from the model and the dichotomy (VD1)**: the recursion of
`WidthTower.aPrioriBounds_of_expGrowth` for a virtual tower of bounded relative periods. -/
theorem aPrioriBounds (M : VirtualContractionModel T) {P : ℕ} (hP : ∀ k, T.rel k ≤ P)
    (hD : T.Dichotomy) : T.APrioriBounds :=
  T.aPrioriBounds_of_expGrowth hP hD M.expGrowth

end VirtualContractionModel

/-- **Lemma VT1 from models.** If every virtual tower of bounded relative periods of a boundary
parameter of the virtual Molecule has a virtual contraction model, Lemma VT1 holds. -/
theorem virtualTeichmuller_of_models (G : Geometry)
    (h : ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
      G.IsVirtual c → ∀ T, G.vtower c = some T → (∃ P : ℕ, ∀ k, T.rel k ≤ P) →
        Nonempty (VirtualContractionModel T)) :
    G.VirtualTeichmuller := by
  intro c hc hi hv T hT hb
  obtain ⟨M⟩ := h c hc hi hv T hT hb
  exact M.expGrowth

/-! ### Compactness of the types: finitely many types give a uniform displacement -/

/-- **Finitely many types give a uniform displacement.** If the displacement of the model orbit at
the level `k` is bounded by a function of the type of the level, and there are finitely many types,
it is bounded by one constant: the compactness of the types of bounded relative period. -/
theorem exists_uniform_displacement {ι : Type*} [Finite ι] (typ : ℕ → ι) (D : ι → ℝ)
    {δ : ℕ → ℝ} (h : ∀ k, δ k ≤ D (typ k)) : ∃ δ₀ : ℝ, ∀ k, δ k ≤ δ₀ := by
  obtain ⟨M, hM⟩ := (Set.finite_range D).bddAbove
  exact ⟨M, fun k => (h k).trans (hM ⟨typ k, rfl⟩)⟩

/-- **There are finitely many satellite types of relative period at most `P`**: the rotation numbers
`p / q` with `q ≤ P` and `p < q`. -/
theorem finite_satellite_types (P : ℕ) : {pq : ℕ × ℕ | pq.2 ≤ P ∧ pq.1 < pq.2}.Finite := by
  refine ((Finset.range (P + 1)) ×ˢ (Finset.range (P + 1))).finite_toSet.subset ?_
  rintro ⟨p, q⟩ ⟨hq, hp⟩
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  exact ⟨by omega, by omega⟩

/-! ### The model is satisfiable -/

/-- **The model is not vacuous.** A tower with bounded widths has a virtual contraction model: the
trivial one on the real line, with identity steps and constant width.  So the hypotheses of the model
are consistent with each other; they carry content for the virtual levels only through the leaves,
the domains and the widths that the dictionary supplies. -/
theorem exists_model_of_bounded (T : WidthTower) (h : T.APrioriBounds) :
    Nonempty (VirtualContractionModel T) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨{ X := fun _ => ℝ
            metric := fun _ => inferInstance
            S := fun _ => Set.univ
            R := fun _ x => x
            maps := fun _ _ hx => hx
            lip := fun _ => LipschitzWith.id.lipschitzOnWith
            W := fun k _ => T.width k
            W_nonneg := fun k _ => (T.width_pos k).le
            quasi := fun k x _ y _ =>
              le_mul_of_one_le_left (T.width_pos k).le (Real.one_le_exp (by positivity))
            x₀ := 0
            x₀_mem := Set.mem_univ _
            width_eq := fun n => rfl
            a := fun _ => 0
            a_mem := fun _ => Set.mem_univ _
            δ := 0
            disp := fun k => by simp
            d₀ := 0
            init := by simp
            w₀ := w
            width_a := fun k => hw k }⟩

end

end MLC.Research.WVT
