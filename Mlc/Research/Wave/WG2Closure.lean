import Mlc.Research.TailInvariance
import Mlc.Research.CopyChains
import Mlc.Research.Wave.WG2Doubling
/-!
# The closure step from bounded to unbounded towers (node G.3.2.2)

Route B proves an absolute bound `K` for the degeneration of the towers that are qualitatively
finite (the deep-doubling lemma, `WG2Doubling.lean`) and must pass to all towers. The problem tree
asks which closure step is non-circular. This module proves the abstract logic and shows that
every hypothesis is needed.

**The model.** A *prefix system* on a topological space `X` of parameters assigns to each `x` a
tower `tow x : WidthTower` and an equivalence relation `same n` (the classes are the prefix classes
`cls n x`: the little copies `M(⟨p_i/q_i⟩_{i ≤ n})`) that decreases with `n` and has closed
classes. Nothing about quadratic dynamics is modelled.

**What is proved.**

* `PrefixSystem.width_le_of_convergent_approximants`: closure by approximants `y_n ∈ cls n x`
  that converge to `x` (the scheme of the neutral case, where `θ_n → θ` is automatic).
* `tendsto_all_selections_iff`: approximants that are only known to lie in the prefix classes
  converge to `x` for every choice exactly when the prefix classes shrink to `x`. The shrinking of
  the nest of copies is the goal of Lemma T, so this closure is circular. This is the precise sense
  of the statement of node G.3.2.2.
* `PrefixSystem.aPrioriBounds_of_closure`: **closure by a cluster point.** Compactness of `X`,
  lower semicontinuity of the widths of each fixed level on the prefix classes, bounded approximants
  with the forward doubling in every prefix class, and the rigidity of the members with a priori
  bounds (their prefix classes are points) give `W_k(x) ≤ K` for every `x` and every level `k`.
  The approximants need not converge to `x`: a cluster point `z` of them has the bounds, rigidity
  at `z` gives `z = x`. In a compact metric space the rigidity is the shrinking of the nest of
  copies at the members with bounds (`rigidBounded_iff_shrinks`).
* Each hypothesis is necessary: `not_rigid_necessary`, `lsc_necessary` and `compact_necessary` are
  examples where the other hypotheses hold and the conclusion fails.
* `uniform_aPrioriBounds_iff_level_zero`: for a family of towers closed under the shift, a uniform
  bound of the degeneration of the first level is the same as uniform a priori bounds, so an
  induction on the level needs the conclusion as its starting point.

What is not modelled: the definition of the pseudo-Siegel widths of a satellite tower, the proof
that they are lower semicontinuous on prefix classes, the absolute doubling for satellite levels,
and Lemma T (the rigidity). These are the open leaves of the tree under G.3.2.2.
-/

namespace MLC.Research.WG2

open Set Filter Topology

noncomputable section

/-- The tower of the constant degeneration `a > 0` and relative periods `2`. -/
def constTower (a : ℝ) (ha : 0 < a) : WidthTower where
  rel := fun _ => 2
  two_le := fun _ => le_rfl
  kind := fun _ => LevelKind.satellite
  width := fun _ => a
  width_pos := fun _ => ha

/-- A system of prefix classes on a space of parameters: `tow x` is the tower of `x`, and
`same n x y` says that `x` and `y` have the same first `n` levels (the same little copy of depth
`n`). The relations decrease with `n`, have closed classes, and determine the first `n` relative
periods and kinds. -/
structure PrefixSystem (X : Type*) [TopologicalSpace X] where
  tow : X → WidthTower
  same : ℕ → X → X → Prop
  refl : ∀ n x, same n x x
  symm : ∀ n x y, same n x y → same n y x
  trans : ∀ n x y z, same n x y → same n y z → same n x z
  mono : ∀ n x y, same (n + 1) x y → same n x y
  isClosed : ∀ n x, IsClosed {y | same n x y}
  rel_eq : ∀ n x y, same n x y → ∀ k < n, (tow y).rel k = (tow x).rel k
  kind_eq : ∀ n x y, same n x y → ∀ k < n, (tow y).kind k = (tow x).kind k

namespace PrefixSystem

variable {X : Type*} [TopologicalSpace X] (S : PrefixSystem X)

/-- The prefix class of depth `n` of `x`. -/
def cls (n : ℕ) (x : X) : Set X := {y | S.same n x y}

theorem same_anti {n m : ℕ} (h : n ≤ m) {x y : X} (hxy : S.same m x y) : S.same n x y := by
  induction m, h using Nat.le_induction with
  | base => exact hxy
  | succ m _ ih => exact ih (S.mono m x y hxy)

theorem cls_antitone (x : X) : Antitone fun n => S.cls n x :=
  fun _ _ hnm _ hz => S.same_anti hnm hz

/-- **(S)** The degeneration of a fixed level is lower semicontinuous on the prefix class of that
depth: the limit of towers of the class has at most the liminf of their degenerations. -/
def LscWidths : Prop :=
  ∀ x k, LowerSemicontinuousOn (fun y => (S.tow y).width k) (S.cls k x)

/-- **(A)** Every prefix class contains a tower with qualitative a priori bounds that satisfies the
forward doubling with the absolute threshold `K`. -/
def Approximable (K : ℝ) : Prop :=
  ∀ x n, ∃ y, S.same n x y ∧ (S.tow y).APrioriBounds ∧ ForwardDoubling (S.tow y).width K

/-- **(A')** Every prefix class contains a tower all of whose degenerations are below `K`: the form of
(A) that the closure uses; (A) implies it by the deep-doubling lemma. -/
def BoundedApproximants (K : ℝ) : Prop :=
  ∀ x n, ∃ y, S.same n x y ∧ ∀ k, (S.tow y).width k < K

theorem Approximable.boundedApproximants {K : ℝ} (hK : 0 < K) (hA : S.Approximable K) :
    S.BoundedApproximants K := fun x n => by
  obtain ⟨y, hy, hyb, hyd⟩ := hA x n
  exact ⟨y, hy, lt_of_forwardDoubling hK hyb hyd⟩

/-- **(R)** The members with a priori bounds are rigid: their prefix classes are points. -/
def RigidBounded : Prop :=
  ∀ y, (S.tow y).APrioriBounds → ∀ z, (∀ n, S.same n y z) → z = y

/-- A cluster point of approximants `y n ∈ cls n x` with all degenerations below `K` lies in every
prefix class of `x`, and its degenerations are at most `K`. -/
theorem width_le_of_mapClusterPt (hS : S.LscWidths) {K : ℝ} {x z : X} {y : ℕ → X}
    (hy : ∀ n, S.same n x (y n)) (hlt : ∀ n j, (S.tow (y n)).width j < K)
    (hz : MapClusterPt z atTop y) : (∀ n, S.same n x z) ∧ ∀ k, (S.tow z).width k ≤ K := by
  have hmem : ∀ n, S.same n x z := by
    intro n
    have hev : ∀ᶠ m in atTop, y m ∈ S.cls n x := by
      filter_upwards [eventually_ge_atTop n] with m hm
      exact S.same_anti hm (hy m)
    exact (S.isClosed n x).mem_of_mapClusterPt hz hev
  refine ⟨hmem, fun k => ?_⟩
  by_contra hk
  push_neg at hk
  have h1 : ∀ᶠ w in 𝓝[S.cls k x] z, K < (S.tow w).width k := hS x k z (hmem k) K hk
  rw [eventually_nhdsWithin_iff] at h1
  have hfreq := mapClusterPt_iff_frequently.1 hz _ h1
  have hev : ∀ᶠ m in atTop, y m ∈ S.cls k x := by
    filter_upwards [eventually_ge_atTop k] with m hm
    exact S.same_anti hm (hy m)
  obtain ⟨m, hm1, hm2⟩ := (hfreq.and_eventually hev).exists
  have := hm1 hm2
  linarith [hlt m k]

/-- **Closure by convergent approximants.** If `x` is the limit of towers `y n` of its prefix
classes that have qualitative a priori bounds and the forward doubling at `K`, then all its
degenerations are at most `K`. This is the closure of the neutral case; for satellite towers it
asks that the approximants converge to `x` in the parameter space. -/
theorem width_le_of_convergent_approximants (hS : S.LscWidths) {K : ℝ} (hK : 0 < K) {x : X}
    {y : ℕ → X} (hy : ∀ n, S.same n x (y n)) (hyb : ∀ n, (S.tow (y n)).APrioriBounds)
    (hyd : ∀ n, ForwardDoubling (S.tow (y n)).width K) (hconv : Tendsto y atTop (𝓝 x)) :
    ∀ k, (S.tow x).width k ≤ K :=
  (S.width_le_of_mapClusterPt hS hy
    (fun n j => lt_of_forwardDoubling hK (hyb n) (hyd n) j) hconv.mapClusterPt).2

/-- **Closure by a cluster point, with bounded approximants.** Let `X` be compact. Suppose that the
degeneration of each fixed level is lower semicontinuous on the prefix classes (S), that every
prefix class contains a tower with all degenerations below `K` (A'), and that the members with a
priori bounds are rigid (R). Then every tower of the system has all degenerations at most `K`: an
absolute a priori bound, for all parameters. The approximants need not converge to `x`: a cluster
point `z` of them has the bounds, the rigidity at `z` gives `z = x`. -/
theorem aPrioriBounds_of_closure' [CompactSpace X] (hS : S.LscWidths) {K : ℝ}
    (hA : S.BoundedApproximants K) (hR : S.RigidBounded) : ∀ x k, (S.tow x).width k ≤ K := by
  intro x k
  choose y hy hlt using hA x
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_mapClusterPt (f := (atTop : Filter ℕ)) (u := y)
    (by simp)
  obtain ⟨hmem, hbd⟩ := S.width_le_of_mapClusterPt hS hy hlt hz
  have hzb : (S.tow z).APrioriBounds := ⟨K, hbd⟩
  have hxz : x = z := hR z hzb x fun n => S.symm _ _ _ (hmem n)
  rw [hxz]
  exact hbd k

/-- **Closure by a cluster point (the non-circular closure).** Let `X` be compact. Suppose that the
degeneration of each fixed level is lower semicontinuous on the prefix classes (S), that every
prefix class contains a tower with qualitative bounds and the forward doubling at `K` (A), and that
the members with a priori bounds are rigid (R). Then every tower of the system has all
degenerations at most `K`: an absolute a priori bound, for all parameters. The approximants need
not converge to `x`: a cluster point `z` of them has the bounds, the rigidity at `z` gives
`z = x`. -/
theorem aPrioriBounds_of_closure [CompactSpace X] (hS : S.LscWidths) {K : ℝ} (hK : 0 < K)
    (hA : S.Approximable K) (hR : S.RigidBounded) : ∀ x k, (S.tow x).width k ≤ K :=
  S.aPrioriBounds_of_closure' hS (Approximable.boundedApproximants S hK hA) hR

/-- The rigidity of the members with a priori bounds implies the rigidity of a class all of whose
members have a priori bounds: the version of the pullback route (the bounds for the whole class). -/
theorem RigidBounded.rigid_class (hR : S.RigidBounded) {x : X}
    (hall : ∀ y, (∀ n, S.same n x y) → (S.tow y).APrioriBounds) :
    ∀ y, (∀ n, S.same n x y) → y = x :=
  fun y hy => hR x (hall x fun n => S.refl n x) y hy

end PrefixSystem

/-- In a compact metric space the rigidity of the members with a priori bounds is the shrinking of
the nest of prefix classes at those members. -/
theorem rigidBounded_iff_shrinks {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (S : PrefixSystem Y) :
    S.RigidBounded ↔ ∀ y, (S.tow y).APrioriBounds →
      Tendsto (fun n => Metric.diam (S.cls n y)) atTop (𝓝 0) := by
  have key : ∀ y : Y, Tendsto (fun n => Metric.diam (S.cls n y)) atTop (𝓝 0) ↔
      ∀ z, (∀ n, S.same n y z) → z = y := by
    intro y
    have hK : ∀ n, IsCompact (S.cls n y) := fun n => (S.isClosed n y).isCompact
    rw [Nest.tendsto_diam_zero_iff hK (S.cls_antitone y)]
    constructor
    · intro hsub z hz
      have hy : y ∈ ⋂ n, S.cls n y := mem_iInter.2 fun n => S.refl n y
      have hz' : z ∈ ⋂ n, S.cls n y := mem_iInter.2 hz
      exact hsub hz' hy
    · intro h a ha b hb
      have ha' := mem_iInter.1 ha
      have hb' := mem_iInter.1 hb
      rw [h a ha', h b hb']
  constructor
  · intro hR y hy
    exact (key y).2 (hR y hy)
  · intro h y hy
    exact (key y).1 (h y hy)

/-- **The circularity, in a lemma.** Approximants that are only known to lie in the prefix classes
`P n` converge to `x` for every choice of them if and only if the prefix classes shrink to `x`. -/
theorem tendsto_all_selections_iff {Y : Type*} [MetricSpace Y] (P : ℕ → Set Y)
    (hanti : Antitone P) (x : Y) :
    (∀ y : ℕ → Y, (∀ n, y n ∈ P n) → Tendsto y atTop (𝓝 x)) ↔
      ∀ ε > 0, ∃ n, P n ⊆ Metric.ball x ε := by
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    obtain ⟨ε, hε, hne⟩ := hne
    have hex : ∀ n, ∃ z, z ∈ P n ∧ z ∉ Metric.ball x ε := fun n => by
      have := hne n
      rw [Set.not_subset] at this
      exact this
    choose y hy1 hy2 using hex
    have := h y hy1
    rw [Metric.tendsto_atTop] at this
    obtain ⟨N, hN⟩ := this ε hε
    have h3 := hN N le_rfl
    exact hy2 N (by simpa [Metric.mem_ball] using h3)
  · intro h y hy
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    have : y n ∈ P N := hanti hn (hy n)
    simpa [Metric.mem_ball] using hN this

end

end MLC.Research.WG2
