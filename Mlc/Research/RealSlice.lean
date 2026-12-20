import Mlc.MandelbrotCompact

/-!
# The real slice of the Mandelbrot set

`M ∩ ℝ = [−2, 1/4]`. This is the base of the real-line subclass of question Q33: the classical proofs
of the local connectivity of `M` along the real line (and at `c = −2`) start from it, and they need
the parameter rays and their landing, which the repository does not have yet.

* `mem_mandelbrot_of_real`: for real `x ∈ [−2, 1/4]` the interval `[−β, β]`, with `β² = β − x`,
  `β = (1 + √(1 − 4x)) / 2 ∈ [1/2, 2]`, is invariant under `t ↦ t² + x` and contains `0`, so the orbit of
  `0` is bounded.
* `not_mem_mandelbrot_of_gt`: for real `x > 1/4` the real orbit increases by at least `x − 1/4` at every
  step, so it is unbounded.
* `mandelbrot_real_slice`: `{x : ℝ | (x : ℂ) ∈ M} = [−2, 1/4]` (for `x < −2` the parameter escapes,
  `parameter_gt_two_escapes`).
-/

namespace MLC.Quadratic

open Set

/-- The real orbit stays in `[−β, β]`. -/
theorem orbit_real_bound {x β : ℝ} (hβ : β ^ 2 = β - x) (hβ0 : 0 ≤ β) (hxβ : -β ≤ x) :
    ∀ n : ℕ, ∃ t : ℝ, orbit (x : ℂ) 0 n = (t : ℂ) ∧ |t| ≤ β := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp [orbit], by simpa using hβ0⟩
  | succ n ih =>
    obtain ⟨t, ht, htb⟩ := ih
    refine ⟨t ^ 2 + x, ?_, ?_⟩
    · rw [orbit_succ, ht, fc]; push_cast; ring
    · have h1 : t ^ 2 ≤ β ^ 2 := by
        have := sq_abs t
        nlinarith [abs_nonneg t]
      have h2 : 0 ≤ t ^ 2 := sq_nonneg t
      rw [abs_le]
      constructor <;> nlinarith

/-- **`[−2, 1/4] ⊆ M`.** -/
theorem mem_mandelbrot_of_real {x : ℝ} (h1 : -2 ≤ x) (h2 : x ≤ 1 / 4) :
    (x : ℂ) ∈ MandelbrotSet := by
  set s := Real.sqrt (1 - 4 * x) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - 4 * x := Real.sq_sqrt (by linarith)
  have hs3 : s ≤ 3 := by nlinarith
  set β := (1 + s) / 2 with hβdef
  have hβ : β ^ 2 = β - x := by rw [hβdef]; nlinarith
  have hβ0 : 0 ≤ β := by rw [hβdef]; linarith
  have hxβ : -β ≤ x := by
    -- `β + x = β (2 − β) ≥ 0` since `β ≤ 2`
    have hb2 : β ≤ 2 := by rw [hβdef]; linarith
    nlinarith
  refine ⟨β, fun n => ?_⟩
  obtain ⟨t, ht, htb⟩ := orbit_real_bound hβ hβ0 hxβ n
  rw [ht, Complex.norm_real, Real.norm_eq_abs]
  exact htb

/-- The real orbit for a real parameter. -/
theorem orbit_real (x : ℝ) : ∀ n : ℕ, ∃ t : ℝ, orbit (x : ℂ) 0 n = (t : ℂ) := by
  intro n
  induction n with
  | zero => exact ⟨0, by simp [orbit]⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ^ 2 + x, by rw [orbit_succ, ht, fc]; push_cast; ring⟩

/-- **A real parameter above `1/4` escapes.** -/
theorem not_mem_mandelbrot_of_gt {x : ℝ} (h : 1 / 4 < x) : (x : ℂ) ∉ MandelbrotSet := by
  rintro ⟨B, hB⟩
  choose t ht using orbit_real x
  have hstep : ∀ n, t n + (x - 1 / 4) ≤ t (n + 1) := by
    intro n
    have e : ((t (n + 1) : ℝ) : ℂ) = ((t n ^ 2 + x : ℝ) : ℂ) := by
      rw [← ht (n + 1), orbit_succ, ht n, fc]; push_cast; ring
    have e' : t (n + 1) = t n ^ 2 + x := Complex.ofReal_injective e
    rw [e']
    nlinarith [sq_nonneg (t n - 1 / 2)]
  have hgrow : ∀ n : ℕ, (n : ℝ) * (x - 1 / 4) ≤ t n := by
    intro n
    induction n with
    | zero =>
      have e : ((t 0 : ℝ) : ℂ) = 0 := by rw [← ht 0]; simp [orbit]
      have : t 0 = 0 := by exact_mod_cast e
      simp [this]
    | succ n ih =>
      have := hstep n
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (x - 1 / 4))
  have hpos : 0 < x - 1 / 4 := by linarith
  have h1 : B < (n : ℝ) * (x - 1 / 4) := by
    rw [div_lt_iff₀ hpos] at hn; linarith
  have h2 : ‖orbit (x : ℂ) 0 n‖ ≤ B := hB n
  rw [ht n, Complex.norm_real, Real.norm_eq_abs] at h2
  have h3 := le_abs_self (t n)
  linarith [hgrow n]

/-- **The real slice of the Mandelbrot set is `[−2, 1/4]`.** -/
theorem mandelbrot_real_slice : {x : ℝ | (x : ℂ) ∈ MandelbrotSet} = Icc (-2) (1 / 4) := by
  ext x
  simp only [mem_ofPred_eq, mem_Icc]
  constructor
  · intro hx
    constructor
    · by_contra h
      replace h := not_le.mp h
      apply parameter_gt_two_escapes (c := (x : ℂ)) _ hx
      rw [Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_neg (by linarith)]
      linarith
    · by_contra h
      replace h := not_le.mp h
      exact not_mem_mandelbrot_of_gt h hx
  · rintro ⟨h1, h2⟩
    exact mem_mandelbrot_of_real h1 h2

end MLC.Quadratic
