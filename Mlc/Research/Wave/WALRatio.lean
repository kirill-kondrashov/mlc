import Mlc.Research.ParameterGeometry
import Mathlib

/-!
# Route Y′: shrinking from a uniform limb-ratio inequality

The Yoccoz–Pommerenke–Levin inequality bounds the diameter of the `p/q`-limb of the Mandelbrot set
by `C/q`. A nest of satellite copies `M ⊃ M₁ ⊃ M₂ ⊃ ⋯` with relative periods `q₁, q₂, …` shrinks to a
point as soon as the same inequality holds *relative to each copy*: the `p_{n+1}/q_{n+1}`-limb of
`M_n` has diameter at most `(C / q_{n+1}) diam M_n` with `C` independent of `n`. For relative periods
that are unbounded this *improves* the shrinking (a large period is a blessing for the parameter
geometry, though a curse for the dynamical a priori bounds). This module proves the logic of that
route and the lemma that turns a uniform quasisymmetry of the tuning maps into the uniform ratio.

* `tendsto_zero_of_antitone_frequently_half`: a nonnegative antitone sequence that halves infinitely
  often tends to `0`.
* `tendsto_diam_zero_of_limb_ratio` and `nest_kernel_eq_singleton_of_limb_ratio`: for a connected nest
  whose closed pieces satisfy the ratio inequality at the steps of relative period at least `2C`, and
  relative periods that are unbounded, the diameters tend to `0` and the kernel is `{c}`;
  `nest_locallyConnectedAt_of_limb_ratio`: local connectivity at `c`. The pieces of the nest are the
  decorated limbs of the copies; the passage from the copies to the limbs is Yoccoz's reduction (2.1)
  of the survey.
* `IsQSOn η f A` (`η`-quasisymmetry on a set) and `diam_image_subset_le_of_qs`: an `η`-quasisymmetric
  map multiplies the relative size of a subset by at most `η (3 s)`: if `diam A' ≤ s · diam A` then
  `diam f(A') ≤ η (3 s) · diam f(A)`. For the tuning maps `τ_n : M → M_n` this says that a uniform
  quasisymmetry would carry the absolute inequality of Pommerenke–Levin–Yoccoz at `n = 0` to every
  copy, with `s = C/q` and a power-type `η` giving `(C'/q)^α`.

What is not proved: that the tuning maps are uniformly quasisymmetric (they are not near the roots, and
the limbs of large relative period accumulate at the root: see node T.3.1.4.3.2.2.3), or the
inequality of Pommerenke–Levin–Yoccoz itself.
-/

namespace MLC.Research.WAL

open Set Filter Topology Metric

noncomputable section

/-! ### Halving infinitely often -/

/-- **A nonnegative antitone sequence that halves infinitely often tends to `0`.** -/
theorem tendsto_zero_of_antitone_frequently_half {d : ℕ → ℝ} (hnn : ∀ n, 0 ≤ d n)
    (hanti : Antitone d) (hfreq : ∃ᶠ n in atTop, d (n + 1) ≤ d n / 2) :
    Tendsto d atTop (𝓝 0) := by
  have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hnn n⟩
  have hlim : Tendsto d atTop (𝓝 (⨅ n, d n)) := tendsto_atTop_ciInf hanti hbdd
  set L : ℝ := ⨅ n, d n with hL
  have hL0 : 0 ≤ L := le_ciInf hnn
  have hL' : L = 0 := by
    by_contra hne
    have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
    have hev : ∀ᶠ n in atTop, d n < L + L / 3 :=
      hlim.eventually (gt_mem_nhds (by linarith))
    obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hev).exists
    have h1 : L ≤ d (n + 1) := ciInf_le hbdd (n + 1)
    linarith
  rw [hL'] at hlim
  exact hlim

/-- A sequence of naturals without an upper bound exceeds every bound infinitely often. -/
theorem infinite_setOf_le_of_unbounded {q : ℕ → ℕ} (hq : ∀ P : ℕ, ∃ n, P < q n) (P : ℕ) :
    {m | P ≤ q m}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn⟩ := hq (max P ((Finset.range (a + 1)).sup q))
  refine ⟨n, (le_max_left _ _).trans hn.le, ?_⟩
  by_contra hle
  push_neg at hle
  have h1 := Finset.le_sup (f := q) (Finset.mem_range.mpr (by omega : n < a + 1))
  have h2 := le_max_right P ((Finset.range (a + 1)).sup q)
  omega

/-! ### The ratio inequality along a nest -/

section Nest

variable {S : Set ℂ} {c : ℂ}

/-- The diameters of the closed pieces of a connected nest form an antitone sequence. -/
theorem nest_diam_antitone (D : ConnectedNest S c) :
    Antitone fun n => diam (closure (D.piece n)) := by
  refine antitone_nat_of_succ_le fun n => ?_
  exact Metric.diam_mono (closure_mono (D.nested n)) (D.compact_closure n).isBounded

/-- **Shrinking from a uniform limb ratio.** Let `D` be a connected nest, `q` a sequence of relative
periods, and `C > 0`. If at every step of relative period at least `2C` the closed piece shrinks by
the factor `C / q (n+1)`, and the periods are unbounded, then the diameters of the closed pieces tend
to `0`. -/
theorem tendsto_diam_zero_of_limb_ratio (D : ConnectedNest S c) {q : ℕ → ℕ} {C : ℝ} (hC : 0 < C)
    (hratio : ∀ n, 2 * C ≤ q (n + 1) →
      diam (closure (D.piece (n + 1))) ≤ C / q (n + 1) * diam (closure (D.piece n)))
    (hq : ∀ P : ℕ, ∃ n, P < q n) :
    Tendsto (fun n => diam (closure (D.piece n))) atTop (𝓝 0) := by
  refine tendsto_zero_of_antitone_frequently_half (fun n => Metric.diam_nonneg) (nest_diam_antitone D)
    ?_
  rw [Nat.frequently_atTop_iff_infinite]
  have hinf := infinite_setOf_le_of_unbounded hq ⌈2 * C⌉₊
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨m, hm, ham⟩ := hinf.exists_gt (a + 1)
  refine ⟨m - 1, ?_, by omega⟩
  show diam (closure (D.piece (m - 1 + 1))) ≤ diam (closure (D.piece (m - 1))) / 2
  have hm' : m - 1 + 1 = m := by omega
  rw [hm']
  have hqm : (2 : ℝ) * C ≤ q m :=
    (Nat.le_ceil (2 * C)).trans (by exact_mod_cast (show ⌈2 * C⌉₊ ≤ q m from hm))
  have hqpos : (0 : ℝ) < q m := by linarith
  have hr := hratio (m - 1) (by rw [hm']; exact hqm)
  rw [hm'] at hr
  have hCq : C / q m ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc diam (closure (D.piece m)) ≤ C / q m * diam (closure (D.piece (m - 1))) := hr
    _ ≤ 1 / 2 * diam (closure (D.piece (m - 1))) :=
        mul_le_mul_of_nonneg_right hCq Metric.diam_nonneg
    _ = diam (closure (D.piece (m - 1))) / 2 := by ring

/-- **A uniform limb ratio gives kernel `{c}`.** -/
theorem nest_kernel_eq_singleton_of_limb_ratio (D : ConnectedNest S c) {q : ℕ → ℕ} {C : ℝ}
    (hC : 0 < C)
    (hratio : ∀ n, 2 * C ≤ q (n + 1) →
      diam (closure (D.piece (n + 1))) ≤ C / q (n + 1) * diam (closure (D.piece n)))
    (hq : ∀ P : ℕ, ∃ n, P < q n) : D.kernel = {c} := by
  have hlim := tendsto_diam_zero_of_limb_ratio D hC hratio hq
  refine subset_antisymm (fun z hz => ?_) (singleton_subset_iff.mpr D.mem_kernel)
  have hle : ∀ n, dist z c ≤ diam (closure (D.piece n)) := fun n =>
    Metric.dist_le_diam_of_mem (D.compact_closure n).isBounded (D.kernel_subset_closure n hz)
      (D.mem_closure n)
  have h0 : dist z c ≤ 0 := ge_of_tendsto' hlim hle
  exact mem_singleton_iff.mpr (dist_le_zero.mp h0)

/-- **A uniform limb ratio gives local connectivity at `c`.** -/
theorem nest_locallyConnectedAt_of_limb_ratio (D : ConnectedNest S c) (hc : c ∈ S) {q : ℕ → ℕ}
    {C : ℝ} (hC : 0 < C)
    (hratio : ∀ n, 2 * C ≤ q (n + 1) →
      diam (closure (D.piece (n + 1))) ≤ C / q (n + 1) * diam (closure (D.piece n)))
    (hq : ∀ P : ℕ, ∃ n, P < q n) : LocallyConnectedAtSet S ⟨c, hc⟩ :=
  D.locallyConnectedAt_of_singleton hc (nest_kernel_eq_singleton_of_limb_ratio D hC hratio hq)

end Nest

/-! ### Quasisymmetry transports the relative size of subsets -/

section QS

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- **`η`-quasisymmetry on a set**: `|x - a| ≤ t |x - b|` implies `|f x - f a| ≤ η t |f x - f b|`
for points of the set. -/
def IsQSOn (η : ℝ → ℝ) (f : X → Y) (A : Set X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ A, ∀ t : ℝ, 0 < t → dist x a ≤ t * dist x b →
    dist (f x) (f a) ≤ η t * dist (f x) (f b)

/-- In a set of positive diameter every point of the space has a point of the set at distance at
least a third of the diameter. -/
theorem exists_far_point {A : Set X} (hdiam : 0 < diam A) (x : X) :
    ∃ b ∈ A, diam A / 3 ≤ dist x b := by
  by_contra hcon
  push_neg at hcon
  have : diam A ≤ 2 * (diam A / 3) := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz => ?_
    calc dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
      _ ≤ diam A / 3 + diam A / 3 := by
          rw [dist_comm y x]; exact add_le_add (hcon y hy).le (hcon z hz).le
      _ = 2 * (diam A / 3) := by ring
  linarith

/-- **Quasisymmetric maps preserve the relative size of subsets.** If `f` is `η`-quasisymmetric on a
bounded set `A`, `f A` is bounded and `A' ⊆ A` has `diam A' ≤ s · diam A`, then
`diam f(A') ≤ η (3 s) · diam f(A)`. -/
theorem diam_image_subset_le_of_qs {η : ℝ → ℝ} (hη : ∀ t, 0 ≤ η t) {f : X → Y} {A A' : Set X}
    (hA'A : A' ⊆ A) (hAb : Bornology.IsBounded A) (hfA : Bornology.IsBounded (f '' A)) (hqs : IsQSOn η f A) {s : ℝ}
    (hs : 0 < s) (hdiam : diam A' ≤ s * diam A) : diam (f '' A') ≤ η (3 * s) * diam (f '' A) := by
  by_cases hD : diam A = 0
  · refine Metric.diam_le_of_forall_dist_le (mul_nonneg (hη (3 * s)) (Metric.diam_nonneg (s := f '' A))) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxy : dist x y ≤ 0 := by
      have h1 : dist x y ≤ diam A' := Metric.dist_le_diam_of_mem (hAb.subset hA'A) hx hy
      rw [hD, mul_zero] at hdiam
      exact h1.trans hdiam
    have key := hqs y (hA'A hy) x (hA'A hx) x (hA'A hx) 1 one_pos
      (show dist x y ≤ 1 * dist x x by rw [dist_self, mul_zero]; exact hxy)
    rw [dist_self, mul_zero] at key
    exact key.trans (mul_nonneg (hη (3 * s)) (Metric.diam_nonneg (s := f '' A)))
  have hDpos : 0 < diam A := by
    have h0 : (0 : ℝ) ≤ diam A := Metric.diam_nonneg
    exact lt_of_le_of_ne h0 (Ne.symm hD)
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg (hη (3 * s)) (Metric.diam_nonneg (s := f '' A))) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨b, hb, hfar⟩ := exists_far_point hDpos x
  have hxy : dist x y ≤ s * diam A :=
    (Metric.dist_le_diam_of_mem (hAb.subset hA'A) hx hy).trans hdiam
  have hxb : 0 < dist x b := lt_of_lt_of_le (by positivity) hfar
  have ht : dist x y ≤ 3 * s * dist x b := by nlinarith
  have key : dist (f x) (f y) ≤ η (3 * s) * dist (f x) (f b) := by
    exact hqs y (hA'A hy) b hb x (hA'A hx) (3 * s) (by positivity) ht
  calc dist (f x) (f y) ≤ η (3 * s) * dist (f x) (f b) := key
    _ ≤ η (3 * s) * diam (f '' A) :=
        mul_le_mul_of_nonneg_left
          (Metric.dist_le_diam_of_mem hfA ⟨x, hA'A hx, rfl⟩ ⟨b, hb, rfl⟩) (hη _)

end QS

end

end MLC.Research.WAL
