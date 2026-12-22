import Mlc.Research.DivergentNest
import Mathlib

/-!
# Expansion of the parameter renormalization gives shrinking and rigidity

Route H of the problem trees (hyperbolicity of the renormalization, Lyubich 1999;
Cheraghi–Shishikura, Theorem B and D; Dudko's Question 3.1) obtains the local connectivity of `M`
at `c` in two steps: the straightening maps `R_k` of the parameter renormalization expand the
nested parameter pieces `P_n ∋ c` to pieces of definite size, so the pieces shrink; and two
parameters with the same combinatorics have straightened images at bounded distance, so they
coincide. This module proves the point-set logic of both steps for an arbitrary metric space,
with the expansion as an explicit hypothesis.

* `chain R n` is the `n`-fold straightening `R_{n-1} ∘ ⋯ ∘ R_0`.
* `expands_chain`: if `R_k` expands the distances of the pieces by the factor `lam k` (in the
  coordinates after `k` straightenings) then `chain R n` expands the pieces `P_n` by the product
  `∏_{k<n} lam k`.
* `dist_le_of_scaling`: if the straightened pieces have diameter at most `D`, the diameter of `P_n`
  is at most `D / ∏ lam k`; with a constant factor `lam > 1` the pieces shrink geometrically
  (`dist_lt_of_scaling_const`), which is the form of Cheraghi–Shishikura's
  `diam M(⟨p_i/q_i⟩_{i ≤ n}) ≤ C λⁿ`.
* `tendsto_prod_of_infinitely_many_two_le`: the product of expansion factors `≥ 1` diverges as soon
  as infinitely many factors are `≥ 2`. This is the weakest form of the uniform hypothesis for a
  tower of unbounded relative periods: large relative periods expand more, they do not hurt, so
  that infinitely many definite expansions suffice (`dist_le_of_scaling_infinitely_many`).
* `eq_of_expanding_of_bounded` and `subsingleton_iInter_of_scaling`: expansion plus bounded
  straightened distance is rigidity: the kernel of the nest has at most one point.
* `nest_kernel_eq_singleton_of_scaling`, `nest_locallyConnectedAt_of_scaling` and
  `nest_exists_divergentSubnest_of_scaling`: for the repository's `ConnectedNest`, scaling gives
  kernel `{c}`, hence local connectivity at `c`
  (`ParameterGeometry.lean`) and a subnest with divergent moduli (`DivergentNest.lean`), i.e. the
  conclusion of the phase–parameter relation in moduli form.

What is not proved: that the parameter renormalization of the quadratic family is expanding in any
metric (this is the uniform hyperbolicity that is open for the Molecule and for virtual types), or
that the factors are bounded below by `1` along a tower of unbounded relative periods. The
expansion is a hypothesis, and the docstrings of the hypotheses say what each would mean for `M`.
-/

namespace MLC.Research.WAL

open Set Filter Topology Metric Finset

noncomputable section

section ChainDef

variable {X : Type*}

/-- The `n`-fold straightening `R_{n-1} ∘ ⋯ ∘ R_0`. -/
def chain (R : ℕ → X → X) : ℕ → X → X
  | 0 => id
  | n + 1 => fun x => R n (chain R n x)

@[simp] theorem chain_zero (R : ℕ → X → X) (x : X) : chain R 0 x = x := rfl

@[simp] theorem chain_succ (R : ℕ → X → X) (n : ℕ) (x : X) :
    chain R (n + 1) x = R n (chain R n x) := rfl

end ChainDef

section Chain

variable {X : Type*} [PseudoMetricSpace X]

/-- **Expansion of the iterated straightening.** If the step `k` expands, by the factor `lam k`, the
distances of the points of the piece `P (k+1)` already straightened `k` times, then the `n`-fold
straightening expands the distances of the points of `P n` by the product of the factors. -/
theorem expands_chain (R : ℕ → X → X) (P : ℕ → Set X) (hP : Antitone P) (lam : ℕ → ℝ)
    (hlam : ∀ k, 0 ≤ lam k)
    (hexp : ∀ k, ∀ x ∈ P (k + 1), ∀ y ∈ P (k + 1),
      lam k * dist (chain R k x) (chain R k y) ≤ dist (chain R (k + 1) x) (chain R (k + 1) y)) :
    ∀ n, ∀ x ∈ P n, ∀ y ∈ P n,
      (∏ k ∈ range n, lam k) * dist x y ≤ dist (chain R n x) (chain R n y) := by
  intro n
  induction n with
  | zero => intro x _ y _; simp
  | succ n ih =>
    intro x hx y hy
    have hxn : x ∈ P n := hP (Nat.le_succ n) hx
    have hyn : y ∈ P n := hP (Nat.le_succ n) hy
    have h1 := ih x hxn y hyn
    have h2 := hexp n x hx y hy
    rw [Finset.prod_range_succ]
    calc (∏ k ∈ range n, lam k) * lam n * dist x y
        = lam n * ((∏ k ∈ range n, lam k) * dist x y) := by ring
      _ ≤ lam n * dist (chain R n x) (chain R n y) := mul_le_mul_of_nonneg_left h1 (hlam n)
      _ ≤ _ := h2

/-- **The pieces shrink at the rate of the expansion.** If the `n`-fold straightening maps `P n`
into a set of diameter at most `D`, then `P n` has diameter at most `D` divided by the product of the
expansion factors. -/
theorem dist_le_of_scaling (R : ℕ → X → X) (P : ℕ → Set X) (hP : Antitone P) (lam : ℕ → ℝ)
    (hlam : ∀ k, 0 ≤ lam k)
    (hexp : ∀ k, ∀ x ∈ P (k + 1), ∀ y ∈ P (k + 1),
      lam k * dist (chain R k x) (chain R k y) ≤ dist (chain R (k + 1) x) (chain R (k + 1) y))
    {D : ℝ} (hbd : ∀ n, ∀ x ∈ P n, ∀ y ∈ P n, dist (chain R n x) (chain R n y) ≤ D) (n : ℕ) :
    ∀ x ∈ P n, ∀ y ∈ P n, (∏ k ∈ range n, lam k) * dist x y ≤ D :=
  fun x hx y hy => (expands_chain R P hP lam hlam hexp n x hx y hy).trans (hbd n x hx y hy)

/-- **Geometric shrinking.** With a constant expansion factor `lam > 1` and straightened pieces of
diameter at most `D`, every `ε > 0` is eventually a bound for the diameter of the pieces. -/
theorem dist_lt_of_scaling_const (R : ℕ → X → X) (P : ℕ → Set X) (hP : Antitone P) {lam : ℝ}
    (hlam : 1 < lam)
    (hexp : ∀ k, ∀ x ∈ P (k + 1), ∀ y ∈ P (k + 1),
      lam * dist (chain R k x) (chain R k y) ≤ dist (chain R (k + 1) x) (chain R (k + 1) y))
    {D : ℝ} (hbd : ∀ n, ∀ x ∈ P n, ∀ y ∈ P n, dist (chain R n x) (chain R n y) ≤ D) {ε : ℝ}
    (hε : 0 < ε) : ∃ N, ∀ n, N ≤ n → ∀ x ∈ P n, ∀ y ∈ P n, dist x y < ε := by
  have hlam0 : ∀ _k : ℕ, 0 ≤ lam := fun _ => by linarith
  have key := dist_le_of_scaling R P hP (fun _ => lam) hlam0 hexp hbd
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (D / ε) hlam
  refine ⟨N, fun n hn x hx y hy => ?_⟩
  have h1 := key n x hx y hy
  simp only [prod_const, card_range] at h1
  have hpow : lam ^ N ≤ lam ^ n := pow_le_pow_right₀ hlam.le hn
  have hDε : D < ε * lam ^ N := by
    have := (div_lt_iff₀ hε).mp hN
    linarith
  have hpos : 0 < lam ^ n := pow_pos (by linarith) n
  by_contra hge
  push Not at hge
  have : ε * lam ^ n ≤ lam ^ n * dist x y := by nlinarith
  nlinarith

/-- **Rigidity from expansion.** Two points whose iterated expansions stay at bounded distance are
equal when the expansion factor exceeds `1`. -/
theorem eq_of_expanding_of_bounded {lam D d : ℝ} (hlam : 1 < lam) (hd : 0 ≤ d)
    (h : ∀ n : ℕ, lam ^ n * d ≤ D) : d = 0 := by
  by_contra hne
  have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hne)
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (D / d) hlam
  have h1 := h N
  have h2 : D < lam ^ N * d := (div_lt_iff₀ hdpos).mp hN
  linarith

end Chain

/-- **The kernel of a scaling nest has at most one point**: expansion plus bounded straightened
distance is rigidity. -/
theorem subsingleton_iInter_of_scaling {X : Type*} [MetricSpace X] (R : ℕ → X → X) (P : ℕ → Set X) (hP : Antitone P) {lam : ℝ}
    (hlam : 1 < lam)
    (hexp : ∀ k, ∀ x ∈ P (k + 1), ∀ y ∈ P (k + 1),
      lam * dist (chain R k x) (chain R k y) ≤ dist (chain R (k + 1) x) (chain R (k + 1) y))
    {D : ℝ} (hbd : ∀ n, ∀ x ∈ P n, ∀ y ∈ P n, dist (chain R n x) (chain R n y) ≤ D) :
    (⋂ n, P n).Subsingleton := by
  intro x hx y hy
  have hlam0 : ∀ _k : ℕ, 0 ≤ lam := fun _ => by linarith
  have key := dist_le_of_scaling R P hP (fun _ => lam) hlam0 hexp hbd
  have : dist x y = 0 := by
    refine eq_of_expanding_of_bounded (D := D) hlam dist_nonneg fun n => ?_
    have := key n x (mem_iInter.mp hx n) y (mem_iInter.mp hy n)
    simpa only [prod_const, card_range] using this
  exact dist_eq_zero.mp this

/-! ### Infinitely many definite expansions -/

/-- If every factor is at least `1` and infinitely many are at least `2`, the partial products
diverge. -/
theorem tendsto_prod_of_infinitely_many_two_le {lam : ℕ → ℝ} (h1 : ∀ k, 1 ≤ lam k)
    (hinf : {k | 2 ≤ lam k}.Infinite) :
    Tendsto (fun n => ∏ k ∈ range n, lam k) atTop atTop := by
  classical
  have hprod_pos : ∀ n, 0 < ∏ k ∈ range n, lam k := fun n =>
    Finset.prod_pos fun k _ => lt_of_lt_of_le one_pos (h1 k)
  have hmono : Monotone fun n => ∏ k ∈ range n, lam k := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Finset.prod_range_succ]
    have := hprod_pos n
    nlinarith [h1 n]
  have hcount : ∀ n, (2 : ℝ) ^ ((range n).filter fun k => 2 ≤ lam k).card ≤ ∏ k ∈ range n, lam k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.range_add_one, Finset.filter_insert]
      by_cases h2 : 2 ≤ lam n
      · rw [ite_eq_left h2, Finset.card_insert_of_notMem (by simp), pow_succ]
        have := hprod_pos n
        nlinarith
      · rw [ite_eq_right h2]
        have := hprod_pos n
        nlinarith [h1 n]
  refine tendsto_atTop_atTop_of_monotone hmono fun B => ?_
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨s, hsub, hcard⟩ := hinf.exists_subset_card_eq m
  refine ⟨s.sup id + 1, ?_⟩
  have hsubf : s ⊆ (range (s.sup id + 1)).filter fun k => 2 ≤ lam k := by
    intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hsub hk⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  have hcardle : m ≤ ((range (s.sup id + 1)).filter fun k => 2 ≤ lam k).card :=
    hcard ▸ Finset.card_le_card hsubf
  calc B ≤ 2 ^ m := hm.le
    _ ≤ 2 ^ ((range (s.sup id + 1)).filter fun k => 2 ≤ lam k).card :=
        pow_le_pow_right₀ (by norm_num) hcardle
    _ ≤ _ := hcount _

section ChainInf

variable {X : Type*} [PseudoMetricSpace X]

/-- **Infinitely many definite expansions suffice for shrinking.** If the steps never contract the
pieces and infinitely many of them expand them at least twofold, the pieces shrink: for a tower of
unbounded relative periods, where the expansion of a step with relative period `q` is expected to
grow with `q`, this is the weakest uniform input. -/
theorem dist_lt_of_scaling_infinitely_many (R : ℕ → X → X) (P : ℕ → Set X) (hP : Antitone P)
    (lam : ℕ → ℝ) (h1 : ∀ k, 1 ≤ lam k) (hinf : {k | 2 ≤ lam k}.Infinite)
    (hexp : ∀ k, ∀ x ∈ P (k + 1), ∀ y ∈ P (k + 1),
      lam k * dist (chain R k x) (chain R k y) ≤ dist (chain R (k + 1) x) (chain R (k + 1) y))
    {D : ℝ} (hbd : ∀ n, ∀ x ∈ P n, ∀ y ∈ P n, dist (chain R n x) (chain R n y) ≤ D) {ε : ℝ}
    (hε : 0 < ε) : ∃ N, ∀ n, N ≤ n → ∀ x ∈ P n, ∀ y ∈ P n, dist x y < ε := by
  have hlam0 : ∀ k, 0 ≤ lam k := fun k => by linarith [h1 k]
  have key := dist_le_of_scaling R P hP lam hlam0 hexp hbd
  have htend := tendsto_prod_of_infinitely_many_two_le h1 hinf
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (D / ε))
  refine ⟨N, fun n hn x hx y hy => ?_⟩
  have h2 := key n x hx y hy
  have h3 := hN n hn
  have hpos : 0 < ∏ k ∈ range n, lam k := Finset.prod_pos fun k _ => lt_of_lt_of_le one_pos (h1 k)
  by_contra hge
  push Not at hge
  have : (∏ k ∈ range n, lam k) * ε ≤ (∏ k ∈ range n, lam k) * dist x y := by nlinarith
  have h4 : D < (∏ k ∈ range n, lam k) * ε := (div_lt_iff₀ hε).mp h3
  linarith

end ChainInf

/-! ### Scaling nests in the plane -/

section Nests

variable {S : Set ℂ} {c : ℂ}

/-- **Scaling gives kernel `{c}`.** Let `D` be a connected nest around `c` whose closed pieces are
expanded by a sequence of maps `R_k` with the constant factor `lam > 1` and with straightened images
of bounded diameter. Then the kernel of the nest is `{c}`. -/
theorem nest_kernel_eq_singleton_of_scaling (D : ConnectedNest S c) (R : ℕ → ℂ → ℂ) {lam : ℝ}
    (hlam : 1 < lam)
    (hexp : ∀ k, ∀ x ∈ closure (D.piece (k + 1)), ∀ y ∈ closure (D.piece (k + 1)),
      lam * dist (chain R k x) (chain R k y) ≤ dist (chain R (k + 1) x) (chain R (k + 1) y))
    {B : ℝ} (hbd : ∀ n, ∀ x ∈ closure (D.piece n), ∀ y ∈ closure (D.piece n),
      dist (chain R n x) (chain R n y) ≤ B) : D.kernel = {c} := by
  have hsub : (⋂ n, closure (D.piece n)).Subsingleton :=
    subsingleton_iInter_of_scaling R (fun n => closure (D.piece n))
      (fun _ _ hmn => closure_mono (D.antitone_piece hmn)) hlam hexp hbd
  refine subset_antisymm (fun z hz => ?_) (singleton_subset_iff.mpr D.mem_kernel)
  exact hsub hz D.mem_kernel

/-- **Scaling gives local connectivity at `c`.** -/
theorem nest_locallyConnectedAt_of_scaling (D : ConnectedNest S c) (hc : c ∈ S) (R : ℕ → ℂ → ℂ)
    {lam : ℝ} (hlam : 1 < lam)
    (hexp : ∀ k, ∀ x ∈ closure (D.piece (k + 1)), ∀ y ∈ closure (D.piece (k + 1)),
      lam * dist (chain R k x) (chain R k y) ≤ dist (chain R (k + 1) x) (chain R (k + 1) y))
    {B : ℝ} (hbd : ∀ n, ∀ x ∈ closure (D.piece n), ∀ y ∈ closure (D.piece n),
      dist (chain R n x) (chain R n y) ≤ B) : LocallyConnectedAtSet S ⟨c, hc⟩ :=
  D.locallyConnectedAt_of_singleton hc (nest_kernel_eq_singleton_of_scaling D R hlam hexp hbd)

/-- **Scaling gives a subnest with divergent moduli**: the conclusion of the phase–parameter relation
in moduli form (`Mlc/Research/PhaseParameter.lean`). -/
theorem nest_exists_divergentSubnest_of_scaling (D : ConnectedNest S c) (R : ℕ → ℂ → ℂ) {lam : ℝ}
    (hlam : 1 < lam)
    (hexp : ∀ k, ∀ x ∈ closure (D.piece (k + 1)), ∀ y ∈ closure (D.piece (k + 1)),
      lam * dist (chain R k x) (chain R k y) ≤ dist (chain R (k + 1) x) (chain R (k + 1) y))
    {B : ℝ} (hbd : ∀ n, ∀ x ∈ closure (D.piece n), ∀ y ∈ closure (D.piece n),
      dist (chain R n x) (chain R n y) ≤ B) :
    ∃ D' : ConnectedNest S c, D'.DivergentModuli := by
  have hker := nest_kernel_eq_singleton_of_scaling D R hlam hexp hbd
  refine D.exists_divergentSubnest fun ε hε => ?_
  obtain ⟨n, -, hn⟩ := (D.closure_basis_of_singleton hker).mem_iff.mp (ball_mem_nhds c hε)
  exact ⟨n, hn⟩

end Nests

end

end MLC.Research.WAL
