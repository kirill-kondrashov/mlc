import Mlc.Research.CopyChains

/-!
# Fast satellite chains shrink, and the shrinking chains are generic

The necklace statement asks for the limits of the centres of the nested little copies of `M`
along a word of tunings `a₀ a₁ a₂ ⋯` (`CopyChains.lean`). For the iterates of one window the
relative periods are bounded and the published bounded-type theory applies; Problem 4.3 concerns
the satellite words whose relative periods are unbounded. This file isolates a *soft* passage
through that class, which needs no a priori bound.

**The dynamical input, as hypotheses.** Two published facts enter, both as arguments:

* the tuning `τ_u : M → M_u` of a window `u` is continuous (Douady–Hubbard), so on the compact
  set `M` it is uniformly continuous: a small copy inside `M` stays small inside `M_u`
  (`exists_diam_copyOf_mul_lt`). Here the tunings are a monoid acting continuously on a compact
  metric space, as in `CopyChains.lean`;
* the satellite copies are small for large denominators: the `p/q`-satellite copy lies in the
  `p/q`-limb, whose diameter is `O(1/q)` by the Yoccoz inequality. Abstractly: a family `ι : S → W`
  of windows contains copies of arbitrarily small diameter (`hsmall`).

**What follows.** For every finite word `u` and every `n` there is a threshold `thr u n > 0`
such that appending a window whose copy has diameter below the threshold makes the copy of the
word smaller than `1/(n+1)`. A word that infinitely often appends a window below the threshold of
its prefix (a *fast* word: in the satellite case, the next denominator is large compared with the
modulus of continuity of the tuning by the prefix) has a shrinking nest
(`tendsto_diam_of_frequently_fast`), so its centres converge to a necklace point
(`exists_limit_of_frequently_fast`). In the Baire space `ℕ → S` of the words over `S` the shrinking
words form a residual set (`shrinking_mem_residual`; it contains a dense `G_δ` and needs no Baire
theorem), and so do the words whose centres converge (`convergent_centre_mem_residual`).

**What it does not give.** The threshold is not effective: it is the modulus of continuity of the
tuning by the prefix, and an effective modulus is an a priori bound, the content of Problem 4.3.
A residual set of words can have a complement that is large in every other sense, and the words of
bounded type (all relative periods at most `P`) are not fast in general. The statement therefore
splits the satellite words of unbounded type, as far as the shrinking of copies is concerned, into
the fast words, which shrink unconditionally, and the *slow* words, in which every denominator is
below the threshold of its prefix from some level on; only the slow words need the pseudo-Siegel
bounds. A quantitative criterion of this kind for satellite words is published (Sørensen, cited
in Milnor's expository lectures on local connectivity of Julia sets: if the multipliers decay
fast enough relative to the denominators, `J_c` is not locally connected while `M` is locally
connected at `c`); the version here is soft, abstract and checked in Lean.
-/

namespace MLC.Research

open Set Filter Topology Metric

noncomputable section

namespace FastChain

variable {W X : Type*} [Monoid W] [MulAction W X]

/-- The copy of a product is the image of the copy of the second factor under the first. -/
theorem copyOf_mul (u v : W) : copyOf (X := X) (u * v) = (fun x => u • x) '' copyOf (X := X) v := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨v • x, ⟨x, rfl⟩, (mul_smul u v x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, mul_smul u v x⟩

/-- The partial products of two words agree when the words agree below `n`. -/
theorem prefixProd_congr {a b : ℕ → W} {n : ℕ} (h : ∀ i < n, a i = b i) :
    prefixProd a n = prefixProd b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixProd]
    rw [ih fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

section Compact

variable [MetricSpace X] [CompactSpace X] [ContinuousConstSMul W X]

theorem isBounded_copyOf (w : W) : Bornology.IsBounded (copyOf (X := X) w) :=
  (isCompact_copyOf w).isBounded

/-- **A small copy stays small after tuning.** The tuning by `u` is uniformly continuous on the
compact space, so a copy of diameter below `δ` is carried to a copy of diameter below `ε`. -/
theorem exists_diam_copyOf_mul_lt (u : W) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v : W, diam (copyOf (X := X) v) < δ → diam (copyOf (X := X) (u * v)) < ε := by
  have huc : UniformContinuous fun x : X => u • x :=
    CompactSpace.uniformContinuous_of_continuous (continuous_const_smul u)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun v hv => ?_⟩
  rw [copyOf_mul]
  have hle : diam ((fun x => u • x) '' copyOf (X := X) v) ≤ ε / 2 := by
    refine Metric.diam_le_of_forall_dist_le (half_pos hε).le ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hd (lt_of_le_of_lt (Metric.dist_le_diam_of_mem (isBounded_copyOf v) hx hy) hv)).le
  linarith

/-- The threshold of the word `u` at precision `1/(n+1)`. -/
def thr (X : Type*) [MulAction W X] [MetricSpace X] [CompactSpace X] [ContinuousConstSMul W X]
    (u : W) (n : ℕ) : ℝ :=
  Classical.choose (exists_diam_copyOf_mul_lt (X := X) u (Nat.one_div_pos_of_nat (n := n)))

theorem thr_pos (u : W) (n : ℕ) : 0 < thr X u n :=
  (Classical.choose_spec
    (exists_diam_copyOf_mul_lt (X := X) u (Nat.one_div_pos_of_nat (n := n)))).1

theorem diam_copyOf_mul_lt_of_lt_thr {u v : W} {n : ℕ} (hv : diam (copyOf (X := X) v) < thr X u n) :
    diam (copyOf (X := X) (u * v)) < 1 / ((n : ℝ) + 1) :=
  (Classical.choose_spec
    (exists_diam_copyOf_mul_lt (X := X) u (Nat.one_div_pos_of_nat (n := n)))).2 v hv

theorem diam_copyOf_prefixProd_antitone (a : ℕ → W) :
    Antitone fun n => diam (copyOf (X := X) (prefixProd a n)) := fun _ _ hmn =>
  Metric.diam_mono (copyOf_prefixProd_antitone a hmn) (isBounded_copyOf _)

/-- **Fast words shrink.** If infinitely often the next window has a copy below the threshold of
the prefix, the copies of the partial products shrink to a point. -/
theorem tendsto_diam_of_frequently_fast (a : ℕ → W)
    (h : ∃ᶠ n in atTop, diam (copyOf (X := X) (a n)) < thr X (prefixProd a n) n) :
    Tendsto (fun n => diam (copyOf (X := X) (prefixProd a n))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn, hfast⟩ := (frequently_atTop.1 h) N
  refine ⟨n + 1, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  have h1 : diam (copyOf (X := X) (prefixProd a (n + 1))) < 1 / ((n : ℝ) + 1) :=
    diam_copyOf_mul_lt_of_lt_thr hfast
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    gcongr
  exact lt_of_le_of_lt (diam_copyOf_prefixProd_antitone a hm) (by linarith)

/-- **The necklace point of a fast word.** The centres of a fast word converge, for every base
point, to the only point of the kernel of its nest. -/
theorem exists_limit_of_frequently_fast (a : ℕ → W) (x₀ : X)
    (h : ∃ᶠ n in atTop, diam (copyOf (X := X) (a n)) < thr X (prefixProd a n) n) :
    ∃ Z, (⋂ n, copyOf (X := X) (prefixProd a n)) = {Z} ∧ Tendsto (centre a x₀) atTop (𝓝 Z) :=
  tendsto_centre_of_shrinking a x₀ (tendsto_diam_of_frequently_fast a h)

/-! ### Genericity in the space of words -/

variable {S : Type*} [TopologicalSpace S] [DiscreteTopology S] (ι : S → W)

/-- The words over `S` whose nest of copies shrinks. -/
def Shrinking (X : Type*) [MulAction W X] [MetricSpace X] : Set (ℕ → S) :=
  {a | Tendsto (fun n => diam (copyOf (X := X) (prefixProd (ι ∘ a) n))) atTop (𝓝 0)}

/-- The words whose copies reach diameter below `1/(k+1)`. -/
def Reaches (X : Type*) [MulAction W X] [MetricSpace X] (k : ℕ) : Set (ℕ → S) :=
  {a | ∃ n, diam (copyOf (X := X) (prefixProd (ι ∘ a) n)) < 1 / ((k : ℝ) + 1)}

/-- The words that agree with `a` below `n` form an open set. -/
theorem isOpen_cylinder (a : ℕ → S) (n : ℕ) : IsOpen {b : ℕ → S | ∀ i < n, b i = a i} := by
  have : {b : ℕ → S | ∀ i < n, b i = a i} =
      ⋂ i ∈ Finset.range n, (fun b : ℕ → S => b i) ⁻¹' {a i} := by
    ext b
    simp
  rw [this]
  exact isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)

omit [CompactSpace X] [ContinuousConstSMul W X] in
theorem isOpen_reaches (k : ℕ) : IsOpen (Reaches (S := S) ι X k) := by
  rw [isOpen_iff_forall_mem_open]
  rintro a ⟨n, hn⟩
  refine ⟨{b | ∀ i < n, b i = a i}, fun b hb => ⟨n, ?_⟩, isOpen_cylinder a n, fun i _ => rfl⟩
  rwa [prefixProd_congr (a := ι ∘ b) (b := ι ∘ a) fun i hi => by simp [hb i hi]]

omit [DiscreteTopology S] in
/-- With windows of arbitrarily small copies, every finite word extends to a word that reaches
any precision. -/
theorem dense_reaches
    (hsmall : ∀ δ > 0, ∃ s : S, diam (copyOf (X := X) (ι s)) < δ) (k : ℕ) :
    Dense (Reaches (S := S) ι X k) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨a, ha⟩
  obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.1 hU a ha
  set N := I.sup id + 1
  have hIN : ∀ i ∈ I, i < N := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  obtain ⟨δ, hδ, hδε⟩ := exists_diam_copyOf_mul_lt (X := X) (prefixProd (ι ∘ a) N)
    (Nat.one_div_pos_of_nat (n := k))
  obtain ⟨s, hs⟩ := hsmall δ hδ
  set b := Function.update a N s
  have hba : ∀ i < N, b i = a i := fun i hi => Function.update_of_ne hi.ne _ _
  refine ⟨b, hIU fun i hi => ?_, ⟨N + 1, ?_⟩⟩
  · rw [hba i (hIN i hi)]
    exact (hu i hi).2
  · simp only [prefixProd]
    rw [prefixProd_congr (a := ι ∘ b) (b := ι ∘ a) fun i hi => by simp [hba i hi]]
    have : (ι ∘ b) N = ι s := by simp [b]
    rw [this]
    exact hδε _ hs

omit [TopologicalSpace S] [DiscreteTopology S] in
theorem iInter_reaches_subset_shrinking :
    (⋂ k, Reaches (S := S) ι X k) ⊆ Shrinking (S := S) ι X := by
  intro a ha
  rw [Shrinking, mem_ofPred_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn⟩ := mem_iInter.1 ha k
  refine ⟨n, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  exact lt_of_le_of_lt (diam_copyOf_prefixProd_antitone (ι ∘ a) hm) (hn.trans hk)

/-- **The shrinking words are generic.** If the family `ι` has copies of arbitrarily small
diameter (for the satellite windows: the Yoccoz bound on the limbs), the words over `S` whose nest
of copies shrinks form a residual subset of the space of words: it contains the countable
intersection of the open dense sets `Reaches k`. -/
theorem shrinking_mem_residual
    (hsmall : ∀ δ > 0, ∃ s : S, diam (copyOf (X := X) (ι s)) < δ) :
    Shrinking (S := S) ι X ∈ residual (ℕ → S) :=
  mem_of_superset
    (countable_iInter_mem.2 fun k =>
      residual_of_dense_open (isOpen_reaches ι k) (dense_reaches ι hsmall k))
    (iInter_reaches_subset_shrinking ι)

/-- **The necklace points of generic words.** For a residual set of words over `S`, the centres
`a₀ ⋯ a_{n-1} • x₀` converge. -/
theorem convergent_centre_mem_residual
    (hsmall : ∀ δ > 0, ∃ s : S, diam (copyOf (X := X) (ι s)) < δ) (x₀ : X) :
    {a : ℕ → S | ∃ Z, Tendsto (centre (ι ∘ a) x₀) atTop (𝓝 Z)} ∈ residual (ℕ → S) :=
  mem_of_superset (shrinking_mem_residual ι hsmall) fun a ha => by
    obtain ⟨Z, -, hZ⟩ := tendsto_centre_of_shrinking (ι ∘ a) x₀ ha
    exact ⟨Z, hZ⟩

end Compact

end FastChain

end

end MLC.Research
