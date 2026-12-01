import Mlc.Research.Wave.WDYQuadratic
/-!
# Renormalization levels of `f_c(z) = z² + c`

The levels of the renormalization tower of `c` in the survey (Dudko, arXiv:2512.24171, §3.3, (3.4),
Figure 9) are quadratic-like maps `f_k = f^{q_k} : U_k → V_k`, where `f_{k+1}` is obtained from `f_k`
by iterating, restricting and rescaling. This module defines them and proves the combinatorics of the
periods and the nesting of the filled Julia sets.

* **`IsIterateRestriction f r g`**: `g` is a restriction of the `r`-th iterate of `f`: the orbit of
  every `z ∈ g.dom` stays in `f.dom` for the times `0, …, r - 1` and `g z = f^r z`.
* **`RenormalizationChain c`**: the data of a (finite or infinite) chain of renormalizations of `f_c`:
  `len : ℕ∞` is the number of renormalizations (`⊤` for an infinitely renormalizable `c`); `level k` is
  a quadratic-like map for `k ≤ len`; `level 0` is `f_c` with filled Julia set `K c`; for `k < len` the
  level `k + 1` is a restriction of the `rel k`-th iterate of the level `k` with `rel k ≥ 2`, the critical
  point `0` does not escape from any level (the orbit of `0` remains in the domain, the condition of
  Douady–Hubbard that is equivalent to the connectedness of the filled Julia set), and `rel k` is the
  *first* renormalization period of the level `k` (no `g` with `2 ≤ r < rel k` is a restriction of the
  `r`-th iterate whose filled Julia set contains `0`).
* **Theorems**: the level maps are iterates of `f_c` on their domains (`level_eq_iterate`, with the
  absolute period `absPeriod k = ∏_{j<k} rel j`), the filled Julia sets are nested and contained in
  `K c` (`filled_succ_subset`, `filled_subset_K`), the absolute periods multiply
  (`absPeriod_add`) and divide each other (`absPeriod_dvd`), and `2 ^ k ≤ absPeriod k`.

Dropped (recorded in the tree under `FD.2`): hybrid equivalence of a level to a polynomial
`z² + c_k` (the straightening theorem needs quasiconformal maps), the existence of a chain for a given
`c`, and the uniqueness of the chain up to the choice of the domains. The minimality condition
`first` defines the chain of *first* renormalizations, so the relative periods are the ones of the
survey; the chain is not asserted to be unique.
-/

namespace MLC.Research.WDY

open Set Filter Topology Metric MLC.Quadratic

noncomputable section

/-- **`g` is a restriction of the `r`-th iterate of `f`.** The first `r` points of every `g`-orbit
stay in the domain of `f` and `g` is the `r`-th iterate of `f`. -/
structure IsIterateRestriction {d e : ℕ} (f : PolynomialLike d) (r : ℕ) (g : PolynomialLike e) :
    Prop where
  orbit_mem : ∀ z ∈ g.dom, ∀ j < r, f.toFun^[j] z ∈ f.dom
  eq_iterate : ∀ z ∈ g.dom, g.toFun z = f.toFun^[r] z

namespace IsIterateRestriction

variable {d e : ℕ} {f : PolynomialLike d} {r : ℕ} {g : PolynomialLike e}

theorem dom_subset (h : IsIterateRestriction f r g) (hr : 0 < r) : g.dom ⊆ f.dom :=
  fun z hz => h.orbit_mem z hz 0 hr

/-- The `n`-th iterate of `g` along a point of its filled Julia set is the `r n`-th iterate of `f`. -/
theorem iterate_eq (h : IsIterateRestriction f r g) {z : ℂ} (hz : z ∈ g.filled) (n : ℕ) :
    g.toFun^[n] z = f.toFun^[r * n] z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : r * (n + 1) = r + r * n := by ring
    rw [Function.iterate_succ_apply', h.eq_iterate (g.toFun^[n] z) ((g.mem_filled_iff).1 hz n), ih,
      hmul, Function.iterate_add_apply]

/-- **The filled Julia set of a renormalization is contained in the filled Julia set** of the map
that it renormalizes. -/
theorem filled_subset (h : IsIterateRestriction f r g) (hr : 0 < r) : g.filled ⊆ f.filled := by
  intro z hz
  refine (f.mem_filled_iff).2 fun m => ?_
  have hm : m = r * (m / r) + m % r := (Nat.div_add_mod m r).symm
  rw [hm, add_comm, Function.iterate_add_apply, ← h.iterate_eq hz]
  exact h.orbit_mem _ ((g.mem_filled_iff).1 hz (m / r)) _ (Nat.mod_lt m hr)

/-- The map `f^r` sends the filled Julia set of `g` onto itself. -/
theorem image_iterate_filled (h : IsIterateRestriction f r g) :
    f.toFun^[r] '' g.filled = g.filled := by
  calc f.toFun^[r] '' g.filled = g.toFun '' g.filled :=
        image_congr fun z hz => (h.eq_iterate z hz.1).symm
    _ = g.filled := g.image_filled

end IsIterateRestriction

/-- **A chain of renormalizations of `f_c`**, finite or infinite. Fields indexed by `k` are
meaningful for `k ≤ len` (levels) or `k < len` (steps). See the module docstring. -/
structure RenormalizationChain (c : ℂ) where
  len : ℕ∞
  level : ℕ → QuadraticLike
  rel : ℕ → ℕ
  level_zero_eq : ∀ z ∈ (level 0).dom, (level 0).toFun z = fc c z
  filled_zero : (level 0).filled = K c
  zero_mem_filled : ∀ k : ℕ, (k : ℕ∞) ≤ len → (0 : ℂ) ∈ (level k).filled
  two_le_rel : ∀ k : ℕ, (k : ℕ∞) < len → 2 ≤ rel k
  step : ∀ k : ℕ, (k : ℕ∞) < len → IsIterateRestriction (level k) (rel k) (level (k + 1))
  first : ∀ k : ℕ, (k : ℕ∞) < len → ∀ r : ℕ, 2 ≤ r → r < rel k →
    ∀ g : QuadraticLike, IsIterateRestriction (level k) r g → (0 : ℂ) ∈ g.filled → False

namespace RenormalizationChain

variable {c : ℂ} (C : RenormalizationChain c)

/-- The absolute period `q_k = ∏_{j<k} rel j` of the level `k`: the level `k` is a restriction of
`f_c^{q_k}`. -/
def absPeriod (k : ℕ) : ℕ := ∏ j ∈ Finset.range k, C.rel j

/-- The period of the level `k + n` relative to the level `k`, as in `WidthTower.period`. -/
def relPeriod (k n : ℕ) : ℕ := ∏ j ∈ Finset.range n, C.rel (k + j)

@[simp] theorem absPeriod_zero : C.absPeriod 0 = 1 := by simp [absPeriod]

theorem absPeriod_succ (k : ℕ) : C.absPeriod (k + 1) = C.absPeriod k * C.rel k := by
  simp [absPeriod, Finset.prod_range_succ]

/-- **Multiplicativity of the periods.** The absolute period of the level `k + n` is the absolute period
of the level `k` times the period of the level `k + n` relative to the level `k`. -/
theorem absPeriod_add (k n : ℕ) : C.absPeriod (k + n) = C.absPeriod k * C.relPeriod k n := by
  unfold absPeriod relPeriod
  rw [Finset.prod_range_add]

theorem absPeriod_dvd (k n : ℕ) : C.absPeriod k ∣ C.absPeriod (k + n) :=
  ⟨C.relPeriod k n, C.absPeriod_add k n⟩

theorem lt_of_succ_le {k : ℕ} (h : ((k + 1 : ℕ) : ℕ∞) ≤ C.len) : (k : ℕ∞) < C.len :=
  lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) h

theorem le_of_lt' {k : ℕ} (h : (k : ℕ∞) < C.len) : (k : ℕ∞) ≤ C.len := h.le

theorem succ_le_of_lt {k : ℕ} (h : (k : ℕ∞) < C.len) : ((k + 1 : ℕ) : ℕ∞) ≤ C.len := by
  exact_mod_cast Order.add_one_le_of_lt h

/-- Every absolute period of a level below `len` is at least `2 ^ k`. -/
theorem two_pow_le_absPeriod {k : ℕ} (hk : (k : ℕ∞) ≤ C.len) : 2 ^ k ≤ C.absPeriod k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt := C.lt_of_succ_le hk
    rw [C.absPeriod_succ, pow_succ]
    exact Nat.mul_le_mul (ih hlt.le) (C.two_le_rel k hlt)

theorem absPeriod_pos {k : ℕ} (hk : (k : ℕ∞) ≤ C.len) : 0 < C.absPeriod k :=
  lt_of_lt_of_le (by positivity) (C.two_pow_le_absPeriod hk)

theorem absPeriod_lt_succ {k : ℕ} (hk : (k : ℕ∞) < C.len) : C.absPeriod k < C.absPeriod (k + 1) := by
  rw [C.absPeriod_succ]
  have h1 := C.absPeriod_pos hk.le
  have h2 := C.two_le_rel k hk
  nlinarith

/-- **The level maps are iterates of `f_c`.** On the domain of the level `k` the map of the level is
`f_c^{q_k}` for the absolute period `q_k`. -/
theorem level_eq_iterate {k : ℕ} (hk : (k : ℕ∞) ≤ C.len) :
    ∀ z ∈ (C.level k).dom, (C.level k).toFun z = (fc c)^[C.absPeriod k] z := by
  induction k with
  | zero =>
    intro z hz
    rw [C.level_zero_eq z hz]
    simp
  | succ k ih =>
    intro z hz
    have hlt := C.lt_of_succ_le hk
    have hst := C.step k hlt
    have hmem := hst.orbit_mem z hz
    have key : ∀ r : ℕ, (∀ j < r, (C.level k).toFun^[j] z ∈ (C.level k).dom) →
        (C.level k).toFun^[r] z = (fc c)^[C.absPeriod k * r] z := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ihr =>
        intro hr
        have h1 := ihr fun j hj => hr j (Nat.lt_succ_of_lt hj)
        have h2 := ih (C.le_of_lt' hlt) _ (hr r (Nat.lt_succ_self r))
        have hmul : C.absPeriod k * (r + 1) = C.absPeriod k + C.absPeriod k * r := by ring
        rw [Function.iterate_succ_apply', h2, h1, hmul, Function.iterate_add_apply]
    rw [hst.eq_iterate z hz, key (C.rel k) hmem, C.absPeriod_succ]

/-- **The filled Julia sets of the levels are nested**: `K_{k+1} ⊆ K_k`. -/
theorem filled_succ_subset {k : ℕ} (hk : (k : ℕ∞) < C.len) :
    (C.level (k + 1)).filled ⊆ (C.level k).filled :=
  (C.step k hk).filled_subset (lt_of_lt_of_le zero_lt_two (C.two_le_rel k hk))

/-- **Every level has its filled Julia set inside the filled Julia set `K c` of the polynomial.** -/
theorem filled_subset_K {k : ℕ} (hk : (k : ℕ∞) ≤ C.len) : (C.level k).filled ⊆ K c := by
  induction k with
  | zero => rw [C.filled_zero]
  | succ k ih =>
    have hlt := C.lt_of_succ_le hk
    exact (C.filled_succ_subset hlt).trans (ih hlt.le)

theorem filled_antitone {k n : ℕ} (hkn : k ≤ n) (hn : (n : ℕ∞) ≤ C.len) :
    (C.level n).filled ⊆ (C.level k).filled := by
  induction n, hkn using Nat.le_induction with
  | base => exact subset_rfl
  | succ n hkn ih =>
    have hlt := C.lt_of_succ_le hn
    exact (C.filled_succ_subset hlt).trans (ih hlt.le)

include C in
/-- A chain exists only for parameters of the Mandelbrot set: the critical orbit does not escape. -/
theorem mem_mandelbrotSet : c ∈ MandelbrotSet := by
  have h := C.filled_subset_K (k := 0) (zero_le _) (C.zero_mem_filled 0 (zero_le _))
  exact h

/-- The critical point lies in the filled Julia set of every level. -/
theorem zero_mem_K {k : ℕ} (hk : (k : ℕ∞) ≤ C.len) : (0 : ℂ) ∈ K c :=
  C.filled_subset_K hk (C.zero_mem_filled k hk)

/-- The critical orbit stays in the domain of every level. -/
theorem critical_orbit_mem {k : ℕ} (hk : (k : ℕ∞) ≤ C.len) (n : ℕ) :
    (C.level k).toFun^[n] 0 ∈ (C.level k).dom :=
  ((C.level k).mem_filled_iff).1 (C.zero_mem_filled k hk) n

/-- **The combinatorics of the periods, in one statement**: the absolute periods multiply, divide each
other, are at least `2 ^ k`, and the level map is the iterate `f_c^{q_k}` on its domain. -/
theorem periods_spec :
    (∀ k n : ℕ, C.absPeriod (k + n) = C.absPeriod k * C.relPeriod k n) ∧
      (∀ k n : ℕ, C.absPeriod k ∣ C.absPeriod (k + n)) ∧
      (∀ k : ℕ, (k : ℕ∞) ≤ C.len → 2 ^ k ≤ C.absPeriod k) ∧
      (∀ k : ℕ, (k : ℕ∞) ≤ C.len →
        ∀ z ∈ (C.level k).dom, (C.level k).toFun z = (fc c)^[C.absPeriod k] z) :=
  ⟨C.absPeriod_add, C.absPeriod_dvd, fun _ hk => C.two_pow_le_absPeriod hk,
    fun _ hk => C.level_eq_iterate hk⟩

include C in
/-- **The nesting of the filled Julia sets, in one statement**: `K_{k+1} ⊆ K_k`, every `K_k` lies in
`K c`, and `c` lies in the Mandelbrot set. -/
theorem nesting_spec :
    (∀ k : ℕ, (k : ℕ∞) < C.len → (C.level (k + 1)).filled ⊆ (C.level k).filled) ∧
      (∀ k : ℕ, (k : ℕ∞) ≤ C.len → (C.level k).filled ⊆ K c) ∧ c ∈ MandelbrotSet :=
  ⟨fun _ hk => C.filled_succ_subset hk, fun _ hk => C.filled_subset_K hk, C.mem_mandelbrotSet⟩

end RenormalizationChain

/-! ### The chain of length zero -/

/-- **The trivial chain** of a parameter `c ∈ M`: `f_c` itself as the quadratic-like map
`quadraticLike c (R c + 1)`, with no renormalization. -/
def chainZero {c : ℂ} (hc : c ∈ MandelbrotSet) : RenormalizationChain c :=
  have hR : MLC.Quadratic.R c < MLC.Quadratic.R c + 1 := lt_add_one _
  { len := 0
    level := fun _ => quadraticLike c (MLC.Quadratic.R c + 1) hR
    rel := fun _ => 2
    level_zero_eq := fun _ _ => rfl
    filled_zero := filled_quadraticLike hR
    zero_mem_filled := fun k _ => by
      rw [filled_quadraticLike hR]
      exact hc
    two_le_rel := fun k hk => absurd hk (by simp)
    step := fun k hk => absurd hk (by simp)
    first := fun k hk => absurd hk (by simp) }

@[simp] theorem chainZero_len {c : ℂ} (hc : c ∈ MandelbrotSet) : (chainZero hc).len = 0 := rfl

theorem chainZero_level_zero {c : ℂ} (hc : c ∈ MandelbrotSet) :
    (chainZero hc).level 0 = quadraticLike c (MLC.Quadratic.R c + 1) (lt_add_one _) := rfl

/-! ### Truncation -/

/-- **Truncation**: the first `n ≤ len` renormalizations of a chain form a chain of length `n`. -/
def RenormalizationChain.truncate {c : ℂ} (C : RenormalizationChain c) (n : ℕ∞) (hn : n ≤ C.len) :
    RenormalizationChain c where
  len := n
  level := C.level
  rel := C.rel
  level_zero_eq := C.level_zero_eq
  filled_zero := C.filled_zero
  zero_mem_filled := fun k hk => C.zero_mem_filled k (hk.trans hn)
  two_le_rel := fun k hk => C.two_le_rel k (lt_of_lt_of_le hk hn)
  step := fun k hk => C.step k (lt_of_lt_of_le hk hn)
  first := fun k hk => C.first k (lt_of_lt_of_le hk hn)

@[simp] theorem RenormalizationChain.truncate_len {c : ℂ} (C : RenormalizationChain c) (n : ℕ∞)
    (hn : n ≤ C.len) : (C.truncate n hn).len = n := rfl

theorem RenormalizationChain.truncate_absPeriod {c : ℂ} (C : RenormalizationChain c) (n : ℕ∞)
    (hn : n ≤ C.len) (k : ℕ) : (C.truncate n hn).absPeriod k = C.absPeriod k := rfl

end

end MLC.Research.WDY
