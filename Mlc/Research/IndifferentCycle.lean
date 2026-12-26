import Mlc.Research.RayTurn
import Mlc.Research.OpenBasis
import Mlc.Foundations.FDynCycleContinuation

/-!
# Lemma T at the parameters with an irrationally indifferent cycle

Let `f_{c₀}^n(z₀) = z₀` with a multiplier `λ₀`, `|λ₀| = 1`, that is not a root of unity. **`M` has arbitrarily small open connected neighbourhoods at
`c₀`** (`exists_open_connected_of_indifferent`), so Lemma T holds there (`nonempty_parameterRealization_of_indifferent`). These are the points of the
boundaries of all hyperbolic components with such a multiplier; hyperbolic components do not occur in the statement or in the proof. The theorem on the
local connectivity is classical (Yoccoz).

Proof. Let `ζ(c)` be the continuation of `z₀`, `λ(c)` its multiplier, on a disc about `c₀`. If `c ∈ M` and `|λ(c)| > 1`, a ray of exact period `nm` lands
at `ζ(c)`; let `w` be its turn over one period. Then `x = λ e^{-w/m}` is an `m`-th root of unity (`CycleRoot`), the same for all rays at `ζ(c)`
(`CycleRoot.unique`, by `RayTurn.mul_eq_mul`), it is locally constant in `c ∈ M` (`CycleRoot.eventually`, by `RayTurn.eventually_near`), and it is
near `λ(c)` by the inequality of Yoccoz (`CycleRoot.norm_sub_le`). Let `σ = λ` where `|λ| ≤ 1`, and `σ = x` elsewhere. Then `σ` is continuous on `M` near
`c₀`, and `σ(c) = λ₀` only for `c = c₀`. The set `{|σ - λ₀| < δ}` is small and open in `M`. It is connected (`isPreconnected_of_openMap`): `λ` is
open, and `|λ(c)| ≤ 1` implies `c ∈ M` (`mem_mandelbrot_of_norm_le`), so a relatively clopen part without `c₀` does not meet `{|λ| ≤ 1}`; a fibre of `σ`
in it would be clopen in `M`, but `M` is connected.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c z x y : ℂ} {n : ℕ}

/-! ## The root of unity of a repelling cycle -/

/-- The periods of a periodic angle are the multiples of the least one. -/
lemma exists_exact_period {θ : ℝ} {m : ℕ} (hm : 1 ≤ m) (h : ∃ j : ℤ, (2 : ℝ) ^ m * θ = θ + j) :
    ∃ Q : ℕ, 1 ≤ Q ∧ (∃ j : ℤ, (2 : ℝ) ^ Q * θ = θ + j) ∧ ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → Q ∣ i := by
  classical
  have hex : ∃ Q : ℕ, 1 ≤ Q ∧ ∃ j : ℤ, (2 : ℝ) ^ Q * θ = θ + j := ⟨m, hm, h⟩
  obtain ⟨h1, j, hj⟩ := Nat.find_spec hex
  set Q := Nat.find hex with hQ
  refine ⟨Q, h1, ⟨j, hj⟩, fun i ⟨n, hn⟩ => ?_⟩
  by_contra hd
  have hr : 1 ≤ i % Q := Nat.pos_of_ne_zero fun h => hd (Nat.dvd_of_mod_eq_zero h)
  refine Nat.find_min hex (Nat.mod_lt i h1) ⟨hr, ?_⟩
  obtain ⟨l, hl⟩ := exists_period_mul ⟨j, hj⟩ (i / Q)
  refine ⟨n - 2 ^ (i % Q) * l, ?_⟩
  have e : (2 : ℝ) ^ i = 2 ^ (i % Q) * 2 ^ (Q * (i / Q)) := by rw [← pow_add, Nat.mod_add_div]
  rw [e, mul_assoc, hl] at hn
  push_cast; linear_combination hn

/-- `x = λ e^{-w/m}`, where `λ` is the multiplier of `z` for `f_c^n`, and `w` is the turn of a ray at `z` over its exact period `nm`. -/
def CycleRoot (c z : ℂ) (n : ℕ) (x : ℂ) : Prop := ∃ (θ : ℝ) (m : ℕ) (w : ℂ), 1 ≤ m ∧ (∃ j : ℤ, (2 : ℝ) ^ (n * m) * θ = θ + j) ∧
  (∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → n * m ∣ i) ∧ Lands c θ z ∧ RayTurn c z θ (((n * m : ℕ) : ℝ) * Real.log 2) w ∧
  x = deriv ((fc c)^[n]) z * exp (-(w / m))

lemma exists_cycleRoot (hc : c ∈ MandelbrotSet) (hz : (fc c)^[n] z = z) (hrep : 1 < ‖deriv ((fc c)^[n]) z‖)
    (hmin : Function.minimalPeriod (fc c) z = n) : ∃ x, CycleRoot c z n x := by
  obtain ⟨θ, k, hk, hj, hl⟩ := exists_ray_lands_of_repelling hc hz hrep
  obtain ⟨Q, hQ, hper, hex⟩ := exists_exact_period hk hj
  obtain ⟨m, rfl⟩ : n ∣ Q := by
    obtain ⟨j, hj⟩ := hper
    rw [← hmin]
    exact Function.IsPeriodicPt.minimalPeriod_dvd (iterate_fixed_of_landing hc hj hl)
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h => by simp [h] at hQ
  obtain ⟨w, hw, -⟩ := exists_rayTurn hc hm hz hrep hper hex hl
  exact ⟨_, θ, m, w, hm, hper, hex, hl, hw, rfl⟩

/-- All rays at `z` give the same root of unity. -/
lemma CycleRoot.unique (hc : c ∈ MandelbrotSet) (hz : (fc c)^[n] z = z) (hrep : 1 < ‖deriv ((fc c)^[n]) z‖) (hx : CycleRoot c z n x)
    (hy : CycleRoot c z n y) : x = y := by
  obtain ⟨θ, m, w, hm, hper, -, hl, hw, rfl⟩ := hx
  obtain ⟨θ', m', w', hm', hper', -, hl', hw', rfl⟩ := hy
  have h0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h0' : (m' : ℂ) ≠ 0 := by exact_mod_cast (by omega : m' ≠ 0)
  have : w / m = w' / m' := by
    rw [div_eq_div_iff h0 h0']; linear_combination RayTurn.mul_eq_mul hc hm hm' hz hrep hper hper' hl hl' hw hw'
  rw [this]

/-- The turn in a `CycleRoot`: `e^w = λ^m`, and the inequality of Yoccoz. -/
lemma rayTurn_spec (hc : c ∈ MandelbrotSet) (hz : (fc c)^[n] z = z) (hrep : 1 < ‖deriv ((fc c)^[n]) z‖) {θ : ℝ} {m : ℕ} {w : ℂ} (hm : 1 ≤ m)
    (hper : ∃ j : ℤ, (2 : ℝ) ^ (n * m) * θ = θ + j) (hmin : ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → n * m ∣ i) (hl : Lands c θ z)
    (hw : RayTurn c z θ (((n * m : ℕ) : ℝ) * Real.log 2) w) :
    (deriv ((fc c)^[n]) z * exp (-(w / m))) ^ m = 1 ∧ ‖w‖ ^ 2 ≤ 2 * (m * n * Real.log 2 * Real.log ‖deriv ((fc c)^[n]) z‖) := by
  obtain ⟨w', hw', he, h⟩ := exists_rayTurn hc hm hz hrep hper hmin hl
  obtain rfl := hw'.unique hw
  have h0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  refine ⟨?_, h⟩
  rw [mul_pow, ← he, ← Complex.exp_nat_mul, ← Complex.exp_add, show w' + m * -(w' / m) = 0 by field_simp; ring, Complex.exp_zero]

lemma CycleRoot.pow_eq_one (hc : c ∈ MandelbrotSet) (hz : (fc c)^[n] z = z) (hrep : 1 < ‖deriv ((fc c)^[n]) z‖) (hx : CycleRoot c z n x) :
    ∃ m : ℕ, 1 ≤ m ∧ x ^ m = 1 := by
  obtain ⟨θ, m, w, hm, hper, hmin, hl, hw, rfl⟩ := hx
  exact ⟨m, hm, (rayTurn_spec hc hz hrep hm hper hmin hl hw).1⟩

/-- The bound for the distance of the root of unity from the multiplier `l`. -/
def rootRadius (n : ℕ) (l : ℂ) : ℝ := Real.sqrt (2 * n * Real.log 2 * Real.log (max 1 ‖l‖))

lemma CycleRoot.norm_sub_le (hc : c ∈ MandelbrotSet) (hz : (fc c)^[n] z = z) (hrep : 1 < ‖deriv ((fc c)^[n]) z‖) (hx : CycleRoot c z n x)
    (hr : rootRadius n (deriv ((fc c)^[n]) z) ≤ 1) : ‖x - deriv ((fc c)^[n]) z‖ ≤ 2 * rootRadius n (deriv ((fc c)^[n]) z) := by
  obtain ⟨θ, m, w, hm, hper, hmin, hl, hw, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := rayTurn_spec hc hz hrep hm hper hmin hl hw
  set l := deriv ((fc c)^[n]) z
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h3 : ‖w / m‖ ≤ rootRadius n l := by
    refine Real.le_sqrt_of_sq_le ?_
    have hA : 0 ≤ 2 * n * Real.log 2 * Real.log ‖l‖ :=
      mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))) (Real.log_nonneg hrep.le)
    rw [max_eq_right hrep.le, norm_div, Complex.norm_natCast, div_pow, div_le_iff₀ (by positivity)]
    calc ‖w‖ ^ 2 ≤ 2 * n * Real.log 2 * Real.log ‖l‖ * m := by linarith
      _ ≤ _ := by gcongr; nlinarith
  have h4 : ‖l * exp (-(w / m))‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 (by omega)
  have h5 : l * exp (-(w / m)) - l = -(l * exp (-(w / m)) * (exp (w / m) - 1)) := by
    rw [mul_sub, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]; ring
  rw [h5, norm_neg, norm_mul, h4, one_mul]
  exact (Complex.norm_exp_sub_one_le (h3.trans hr)).trans (by linarith)

/-- **The root of unity is locally constant on `M`.** -/
lemma CycleRoot.eventually (hc : c ∈ MandelbrotSet) {ζ : ℂ → ℂ} (hζ : ContinuousAt ζ c) (hfix : ∀ᶠ c' in 𝓝 c, (fc c')^[n] (ζ c') = ζ c')
    (hrep : 1 < ‖deriv ((fc c)^[n]) (ζ c)‖) (hx : CycleRoot c (ζ c) n x) : ∀ᶠ c' in 𝓝 c, c' ∈ MandelbrotSet → CycleRoot c' (ζ c') n x := by
  obtain ⟨θ, m, w, hm, hper, hmin, hl, hw, rfl⟩ := hx
  have hz := hfix.self_of_nhds
  have hQ : 1 ≤ n * m := Nat.mul_pos (one_le_of_repelling hrep) hm
  set lam : ℂ → ℂ := fun c' => deriv ((fc c')^[n]) (ζ c') with hlam
  have hlamc : ContinuousAt lam c := by
    have e : lam = fun c' => iterDeriv n (c', ζ c') := funext fun c' => MLC.Foundations.Form.deriv_iterate_fc _ _ _
    rw [e]; exact ContinuousAt.comp (g := iterDeriv n) (continuous_iterDeriv n).continuousAt (continuousAt_id.prodMk hζ)
  have hrepQ : 1 < ‖deriv ((fc c)^[n * m]) (ζ c)‖ := by
    rw [Function.iterate_mul, (HasDerivAt.iterate _ (differentiable_iterate_fc c n _).hasDerivAt hz m).deriv, norm_pow]
    exact one_lt_pow₀ hrep (by omega)
  have hfixQ : ∀ᶠ c' in 𝓝 c, (fc c')^[n * m] (ζ c') = ζ c' := hfix.mono fun c' h => by
    rw [Function.iterate_mul]; exact Function.iterate_fixed h m
  have hl0 : lam c ≠ 0 := norm_pos_iff.1 (by linarith [show 1 < ‖lam c‖ from hrep])
  -- `1` is isolated in the roots of unity
  have hiso : ∀ᶠ u : ℂ in 𝓝 1, u ^ m = 1 → u = 1 := by
    have hf : {u : ℂ | u ^ m = 1 ∧ u ≠ 1}.Finite := by
      refine (Polynomial.nthRoots m (1 : ℂ)).toFinset.finite_toSet.subset fun u hu => ?_
      simpa using (Polynomial.mem_nthRoots (by omega)).2 hu.1
    filter_upwards [hf.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl : (1 : ℂ) ∈ {u : ℂ | u ^ m = 1 ∧ u ≠ 1}ᶜ)] with u hu h1
    by_contra h2; exact hu ⟨h1, h2⟩
  have hg : ContinuousAt (fun q : ℂ × ℂ => q.1 / lam c * exp (-(q.2 / m))) (lam c, 0) := by fun_prop
  have hev : ∀ᶠ q : ℂ × ℂ in 𝓝 (lam c, 0), (q.1 / lam c * exp (-(q.2 / m))) ^ m = 1 → q.1 / lam c * exp (-(q.2 / m)) = 1 :=
    hg.eventually (by simpa [div_self hl0] using hiso)
  rw [nhds_prod_eq] at hev
  obtain ⟨p₁, hp₁, p₂, hp₂, hp⟩ := Filter.eventually_prod_iff.1 hev
  obtain ⟨ε, hε, hε2⟩ := Metric.eventually_nhds_iff.1 hp₂
  filter_upwards [hfix, continuousAt_const.eventually_lt hlamc.norm hrep, hlamc.eventually hp₁, lands_eventually hc hζ hQ hper hrepQ hfixQ hl,
    RayTurn.eventually_near hc hζ hQ hper hrepQ hfixQ hl hw hε] with c' h1 h2 h3 h4 h5 hc'
  obtain ⟨w', hw', -⟩ := exists_rayTurn hc' hm h1 h2 hper hmin (h4 hc')
  refine ⟨θ, m, w', hm, hper, hmin, h4 hc', hw', ?_⟩
  have r1 := (rayTurn_spec hc hz hrep hm hper hmin hl hw).1
  have r2 := (rayTurn_spec hc' h1 h2 hm hper hmin (h4 hc') hw').1
  have h6 := hp h3 (hε2 (y := w' - w) (by simpa using h5 hc' w' (h4 hc') hw'))
  have e : lam c' * exp (-(w' / m)) = (lam c' / lam c * exp (-((w' - w) / m))) * (lam c * exp (-(w / m))) := by
    rw [show -(w' / m) = -((w' - w) / m) + -(w / m) by ring, Complex.exp_add]; field_simp
  have h7 := h6 (by
    have h8 : (lam c' * exp (-(w' / m))) ^ m = 1 := r2
    rwa [e, mul_pow, r1, mul_one] at h8)
  show lam c * exp (-(w / m)) = lam c' * exp (-(w' / m))
  rw [e, h7, one_mul]

/-! ## The local retraction -/

open Classical in
/-- `σ`: the multiplier of `ζ(c)` if its modulus is at most `1`, and the root of unity of the rays at `ζ(c)` otherwise. -/
def cycleMap (ζ : ℂ → ℂ) (n : ℕ) (c : MandelbrotSet) : ℂ :=
  if ‖deriv ((fc c)^[n]) (ζ c)‖ ≤ 1 then deriv ((fc c)^[n]) (ζ c) else if h : ∃ x, CycleRoot c (ζ c) n x then h.choose else 0

lemma cycleMap_of_le {ζ : ℂ → ℂ} {c : MandelbrotSet} (h : ‖deriv ((fc c)^[n]) (ζ c)‖ ≤ 1) : cycleMap ζ n c = deriv ((fc c)^[n]) (ζ c) :=
  ite_eq_left h

lemma cycleRoot_cycleMap {ζ : ℂ → ℂ} {c : MandelbrotSet} (h : 1 < ‖deriv ((fc c)^[n]) (ζ c)‖) (hz : (fc c)^[n] (ζ c) = ζ c)
    (hmin : Function.minimalPeriod (fc c) (ζ c) = n) : CycleRoot c (ζ c) n (cycleMap ζ n c) := by
  have hex := exists_cycleRoot c.2 hz h hmin
  rw [cycleMap, ite_eq_right (not_le.2 h), dite_eq_left hex]; exact hex.choose_spec

/-- `σ` is locally constant where the cycle is repelling. -/
lemma cycleMap_eventually_eq {ζ : ℂ → ℂ} {c : MandelbrotSet} (hζ : ContinuousAt ζ c)
    (hfix : ∀ᶠ c' in 𝓝 (c : ℂ), (fc c')^[n] (ζ c') = ζ c' ∧ Function.minimalPeriod (fc c') (ζ c') = n)
    (h : 1 < ‖deriv ((fc c)^[n]) (ζ c)‖) : ∀ᶠ c' in 𝓝 c, cycleMap ζ n c' = cycleMap ζ n c := by
  have hz := hfix.self_of_nhds
  have hlamc : ContinuousAt (fun c' => ‖deriv ((fc c')^[n]) (ζ c')‖) (c : ℂ) := by
    have e : (fun c' => deriv ((fc c')^[n]) (ζ c')) = fun c' => iterDeriv n (c', ζ c') :=
      funext fun c' => MLC.Foundations.Form.deriv_iterate_fc _ _ _
    refine ContinuousAt.norm ?_
    rw [e]; exact ContinuousAt.comp (g := iterDeriv n) (continuous_iterDeriv n).continuousAt (continuousAt_id.prodMk hζ)
  have h1 := (cycleRoot_cycleMap h hz.1 hz.2).eventually c.2 hζ (hfix.mono fun _ h => h.1) h
  filter_upwards [(continuous_subtype_val.tendsto c).eventually (h1.and (hfix.and (continuousAt_const.eventually_lt hlamc h)))] with c' h2
  exact (cycleRoot_cycleMap h2.2.2 h2.2.1.1 h2.2.1.2).unique c'.2 h2.2.1.1 h2.2.2 (h2.1 c'.2)

/-- **`σ` is continuous.** -/
theorem continuousAt_cycleMap {ζ : ℂ → ℂ} {c : MandelbrotSet} (hζ : ContinuousAt ζ c)
    (hfix : ∀ᶠ c' in 𝓝 (c : ℂ), (fc c')^[n] (ζ c') = ζ c' ∧ Function.minimalPeriod (fc c') (ζ c') = n) : ContinuousAt (cycleMap ζ n) c := by
  rcases lt_or_ge 1 ‖deriv ((fc c)^[n]) (ζ c)‖ with h | h
  · exact continuousAt_const.congr ((cycleMap_eventually_eq hζ hfix h).mono fun _ e => e.symm)
  have hm : ContinuousAt (fun c' : MandelbrotSet => deriv ((fc c')^[n]) (ζ c')) c := by
    have e : (fun c' : MandelbrotSet => deriv ((fc c')^[n]) (ζ c')) = fun c' : MandelbrotSet => iterDeriv n (c', ζ c') :=
      funext fun c' => MLC.Foundations.Form.deriv_iterate_fc _ _ _
    rw [e]
    exact ContinuousAt.comp (g := iterDeriv n) (continuous_iterDeriv n).continuousAt
      (continuous_subtype_val.continuousAt.prodMk (ContinuousAt.comp (g := ζ) hζ continuous_subtype_val.continuousAt))
  have hR : ContinuousAt (fun c' : MandelbrotSet => rootRadius n (deriv ((fc c')^[n]) (ζ c'))) c :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul ((continuousAt_const.max hm.norm).log (by positivity)))
  have hR0 : rootRadius n (deriv ((fc c)^[n]) (ζ c)) = 0 := by simp [rootRadius, max_eq_left h]
  have hdist : ∀ᶠ c' in 𝓝 c, ‖cycleMap ζ n c' - deriv ((fc c')^[n]) (ζ c')‖ ≤ 2 * rootRadius n (deriv ((fc c')^[n]) (ζ c')) := by
    filter_upwards [hR.eventually_lt continuousAt_const (by rw [hR0]; exact one_pos), (continuous_subtype_val.tendsto c).eventually hfix] with c' h1 h3
    rcases lt_or_ge 1 ‖deriv ((fc c')^[n]) (ζ c')‖ with h2 | h2
    · exact (cycleRoot_cycleMap h2 h3.1 h3.2).norm_sub_le c'.2 h3.1 h2 h1.le
    · rw [cycleMap_of_le h2, sub_self, norm_zero]; exact mul_nonneg two_pos.le (Real.sqrt_nonneg _)
  have h1 : Tendsto (fun c' : MandelbrotSet => cycleMap ζ n c' - deriv ((fc c')^[n]) (ζ c')) (𝓝 c) (𝓝 0) :=
    squeeze_zero_norm' hdist (by have := hR.tendsto.const_mul 2; rwa [hR0, mul_zero] at this)
  have h2 := h1.add hm.tendsto
  rw [zero_add, ← cycleMap_of_le h] at h2
  exact h2.congr fun c' => sub_add_cancel _ _

/-! ## Connected neighbourhoods -/

/-- `|λ(c)| ≤ 1` implies `c ∈ M`, for an open multiplier map `λ`. -/
lemma mem_mandelbrot_of_norm_le {lam : ℂ → ℂ} {B : Set ℂ} (hB : IsOpen B) (hopen : ∀ s ⊆ B, IsOpen s → IsOpen (lam '' s))
    (hM : ∀ c ∈ B, ‖lam c‖ < 1 → c ∈ MandelbrotSet) (hc : c ∈ B) (h : ‖lam c‖ ≤ 1) : c ∈ MandelbrotSet := by
  by_contra hcM
  have h1 := (hopen (B ∩ MandelbrotSetᶜ) inter_subset_left (hB.inter isClosed_mandelbrot.isOpen_compl)).mem_nhds (mem_image_of_mem lam ⟨hc, hcM⟩)
  have h2 : Tendsto (fun t : ℝ => (t : ℂ) * lam c) (𝓝[<] 1) (𝓝 (lam c)) :=
    ((Complex.continuous_ofReal.mul continuous_const).tendsto' 1 _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨x, ⟨hxB, hxM⟩, hx⟩, ht1, ht0⟩ := ((h2.eventually_mem h1).and (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (zero_lt_one' ℝ))))).exists
  have ht1 : t < 1 := ht1
  refine hxM (hM x hxB ?_)
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  nlinarith [norm_nonneg (lam c)]

/-- **A relatively clopen part `N \ u` of `N` without `c₀` does not meet `D`**, if an open map `lam` sends `D ∩ N` to the convex set
`{|x| ≤ 1, |x - l| < δ}`, a point near `D ∩ N` with `|lam| ≤ 1` is in `D`, and `lam = l` only at `c₀`. -/
lemma subset_of_openMap {lam : ℂ → ℂ} {l : ℂ} {c₀ : MandelbrotSet} {r δ : ℝ} {N u D : Set MandelbrotSet} (hu : IsOpen u) (hv : IsOpen (N \ u))
    (hcu : c₀ ∈ u) (hl : ‖l‖ ≤ 1) (hδ : 0 < δ) (hopen : ∀ s ⊆ ball (c₀ : ℂ) r, IsOpen s → IsOpen (lam '' s)) (hD : IsClosed D)
    (hDr : ∀ c ∈ D, (c : ℂ) ∈ ball (c₀ : ℂ) r) (hlD : ContinuousOn (fun c : MandelbrotSet => lam c) D) (hD1 : ∀ c ∈ D, ‖lam c‖ ≤ 1)
    (hDN : ∀ c ∈ D, c ∈ N ↔ dist (lam c) l < δ) (hiso : ∀ c ∈ D, lam c = l → c = c₀)
    (hDo : ∀ c ∈ D, c ∈ N → c ≠ c₀ → ∀ᶠ c' in 𝓝 (c : ℂ), ‖lam c'‖ ≤ 1 → ∃ h : c' ∈ MandelbrotSet, (⟨c', h⟩ : MandelbrotSet) ∈ D) :
    ∀ b ∈ N, b ∈ D → b ∈ u := by
  have : CompactSpace MandelbrotSet := isCompact_iff_compactSpace.1 isCompact_mandelbrot
  intro b hbN hbD
  by_contra hbu
  set O : Set ℂ := {x | x ∈ ball (c₀ : ℂ) r ∧ ∀ᶠ c' in 𝓝 x, ‖lam c'‖ ≤ 1 → ∃ h : c' ∈ MandelbrotSet, (⟨c', h⟩ : MandelbrotSet) ∈ D ∩ (N \ u)} with hO
  have hOo : IsOpen O := isOpen_ball.inter isOpen_setOfPred_eventually_nhds
  have hEO : ∀ c ∈ D, c ∈ N → c ∉ u → (c : ℂ) ∈ O := fun c hc hcN hcu' => by
    refine ⟨hDr c hc, ?_⟩
    obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 hv
    have hVmem : ∀ x : MandelbrotSet, (x : ℂ) ∈ V ↔ x ∈ N \ u := fun x => by rw [← hVe]; rfl
    filter_upwards [hDo c hc hcN fun e => hcu' (e ▸ hcu), hV.mem_nhds ((hVmem c).2 ⟨hcN, hcu'⟩)] with c' h1 h2 h3
    obtain ⟨h, h4⟩ := h1 h3
    exact ⟨h, h4, (hVmem ⟨c', h⟩).1 h2⟩
  set J := (fun c : MandelbrotSet => lam c) '' (D ∩ uᶜ) with hJ
  have hJc : IsClosed J := ((hD.inter hu.isClosed_compl).isCompact.image_of_continuousOn (hlD.mono inter_subset_left)).isClosed
  have hW : ∀ y ∈ ball l δ ∩ closedBall 0 1, y ∈ lam '' O → ∃ c ∈ D, c ∉ u ∧ lam c = y := by
    rintro _ ⟨-, hy⟩ ⟨x, hx, rfl⟩
    obtain ⟨h, h1⟩ := hx.2.self_of_nhds (by simpa using hy)
    exact ⟨⟨x, h⟩, h1.1, h1.2.2, rfl⟩
  have hV : IsPreconnected (ball l δ ∩ closedBall 0 1) := ((convex_ball _ _).inter (convex_closedBall _ _)).isPreconnected
  have hlV : l ∈ ball l δ ∩ closedBall 0 1 := ⟨mem_ball_self hδ, by simpa using hl⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hV (lam '' O) Jᶜ (hopen _ (fun x hx => hx.1) hOo) hJc.isOpen_compl (fun y hy => by
      by_cases hyJ : y ∈ J
      · obtain ⟨x, ⟨hxD, hxu⟩, rfl⟩ := hyJ
        exact Or.inl ⟨x, hEO x hxD ((hDN x hxD).2 hy.1) hxu, rfl⟩
      · exact Or.inr hyJ) (by
      refine eq_empty_of_forall_notMem fun y ⟨hy, hyW, hyJ⟩ => hyJ ?_
      obtain ⟨c, h1, h2, h3⟩ := hW y hy hyW
      exact ⟨c, ⟨h1, h2⟩, h3⟩) with h | h
  · obtain ⟨c, h1, h2, h3⟩ := hW l hlV (h hlV)
    exact h2 (hiso c h1 h3 ▸ hcu)
  · exact h ⟨(hDN b hbD).1 hbN, by simpa using hD1 b hbD⟩ ⟨b, ⟨hbD, hbu⟩, rfl⟩

/-- **A neighbourhood `N` of `c₀` in `M` is connected** if a map `Φ` is continuous on a closed set `K ⊇ N`, its fibres through `N` are in `N`, and it is
locally constant on every relatively clopen part of `N` without `c₀`: a fibre in such a part would be clopen in `M`. -/
lemma isPreconnected_of_fibres {E : Type*} [TopologicalSpace E] [T1Space E] {Φ : MandelbrotSet → E} {N K : Set MandelbrotSet} {c₀ : MandelbrotSet}
    (hNo : IsOpen N) (hK : IsClosed K) (hNK : N ⊆ K) (hc₀ : c₀ ∈ N) (hΦ : ContinuousOn Φ K) (hfib : ∀ x ∈ K, ∀ a ∈ N, Φ x = Φ a → x ∈ N)
    (hloc : ∀ u : Set MandelbrotSet, IsOpen u → IsOpen (N \ u) → c₀ ∈ u → ∀ b ∈ N, b ∉ u → ∀ᶠ b' in 𝓝 b, Φ b' = Φ b) : IsPreconnected N := by
  have : PreconnectedSpace MandelbrotSet := isPreconnected_iff_preconnectedSpace.1 isConnected_mandelbrot_set.isPreconnected
  have key : ∀ u v : Set MandelbrotSet, IsOpen u → IsOpen v → N ⊆ u ∪ v → N ∩ (u ∩ v) = ∅ → c₀ ∈ u → N ⊆ u := by
    intro u v hu hv huv hd hcu a haN
    by_contra hau
    have hNu : N \ u = N ∩ v := Set.ext fun x => ⟨fun h => ⟨h.1, (huv h.1).resolve_left h.2⟩, fun h => ⟨h.1, fun h2 =>
      (hd ▸ (⟨h.1, h2, h.2⟩ : x ∈ N ∩ (u ∩ v)) : x ∈ (∅ : Set MandelbrotSet))⟩⟩
    have hNuo : IsOpen (N \ u) := by rw [hNu]; exact hNo.inter hv
    have hT : IsClopen {x | x ∈ K ∧ Φ x = Φ a ∧ x ∉ u} := by
      refine ⟨?_, isOpen_iff_mem_nhds.2 fun x ⟨hxK, e, hxu⟩ => ?_⟩
      · have h2 : {x | x ∈ K ∧ Φ x = Φ a ∧ x ∉ u} = K ∩ Φ ⁻¹' {Φ a} ∩ uᶜ := by
          ext x; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
        rw [h2]; exact (hΦ.preimage_isClosed_of_isClosed hK isClosed_singleton).inter hu.isClosed_compl
      · have hxN := hfib x hxK a haN e
        filter_upwards [hloc u hu hNuo hcu x hxN hxu, hNuo.mem_nhds ⟨hxN, hxu⟩] with y h1 h2 using ⟨hNK h2.1, h1.trans e, h2.2⟩
    rcases isClopen_iff.1 hT with h | h
    · exact (h ▸ (⟨hNK haN, rfl, hau⟩ : a ∈ {x | x ∈ K ∧ Φ x = Φ a ∧ x ∉ u}) : a ∈ (∅ : Set MandelbrotSet))
    · exact (h ▸ mem_univ c₀ : c₀ ∈ {x | x ∈ K ∧ Φ x = Φ a ∧ x ∉ u}).2.2 hcu
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hd => ?_
  rcases huv hc₀ with h | h
  · exact Or.inl (key u v hu hv huv hd h)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h)

/-- **The preimage of a small disc under `σ` is connected.** `λ` is an open map on a ball about `c₀`, `σ : M → ℂ` is continuous there, equal to `λ` where
`|λ| ≤ 1`, and locally constant elsewhere; `λ ≠ λ(c₀)` off `c₀`. -/
theorem isPreconnected_of_openMap {lam : ℂ → ℂ} {σ : MandelbrotSet → ℂ} {c₀ : MandelbrotSet} {r ρ δ : ℝ} (hρr : ρ < r) (hρ : 0 < ρ) (hδ : 0 < δ)
    (h0 : ‖lam c₀‖ ≤ 1) (hopen : ∀ s ⊆ ball (c₀ : ℂ) r, IsOpen s → IsOpen (lam '' s))
    (hM : ∀ c ∈ ball (c₀ : ℂ) r, ‖lam c‖ ≤ 1 → c ∈ MandelbrotSet) (hiso : ∀ c ∈ ball (c₀ : ℂ) r, lam c = lam c₀ → c = c₀)
    (hlc : ContinuousOn lam (ball (c₀ : ℂ) r)) (hσS : ∀ c : MandelbrotSet, ‖lam c‖ ≤ 1 → σ c = lam c)
    (hσc : ∀ c : MandelbrotSet, (c : ℂ) ∈ ball (c₀ : ℂ) r → ContinuousAt σ c)
    (hσl : ∀ c : MandelbrotSet, (c : ℂ) ∈ ball (c₀ : ℂ) r → 1 < ‖lam c‖ → ∀ᶠ c' in 𝓝 c, σ c' = σ c)
    (hsmall : ∀ c : MandelbrotSet, dist c c₀ ≤ ρ → dist (σ c) (lam c₀) < δ → dist c c₀ < ρ) :
    IsOpen {c : MandelbrotSet | dist c c₀ < ρ ∧ dist (σ c) (lam c₀) < δ} ∧
      IsPreconnected {c : MandelbrotSet | dist c c₀ < ρ ∧ dist (σ c) (lam c₀) < δ} := by
  set N : Set MandelbrotSet := {c | dist c c₀ < ρ ∧ dist (σ c) (lam c₀) < δ} with hN
  set K : Set MandelbrotSet := {c | dist c c₀ ≤ ρ} with hK
  have hKcl : IsClosed K := isClosed_le (continuous_id.dist continuous_const) continuous_const
  have hKr : ∀ c ∈ K, (c : ℂ) ∈ ball (c₀ : ℂ) r := fun c hc => lt_of_le_of_lt hc hρr
  have hlK : ContinuousOn (fun c : MandelbrotSet => lam c) K := hlc.comp continuous_subtype_val.continuousOn hKr
  have hNo : IsOpen N := isOpen_iff_mem_nhds.2 fun c hc => by
    have h1 : ContinuousAt (fun c' => dist (σ c') (lam c₀)) c := (hσc c (hKr c hc.1.le)).dist continuousAt_const
    exact (((continuous_id.dist continuous_const).continuousAt).eventually_lt (continuousAt_const (y := ρ)) hc.1).and
      (h1.eventually_lt continuousAt_const hc.2)
  have hc₀N : c₀ ∈ N := ⟨by rw [dist_self]; exact hρ, by rw [hσS c₀ h0, dist_self]; exact hδ⟩
  refine ⟨hNo, isPreconnected_of_fibres hNo hKcl (fun c hc => hc.1.le) hc₀N (fun c hc => (hσc c (hKr c hc)).continuousWithinAt)
    (fun x hx a ha e => ⟨hsmall x hx (by rw [e]; exact ha.2), by rw [e]; exact ha.2⟩) fun u hu hv hcu b hbN hbu => ?_⟩
  refine hσl b (hKr b hbN.1.le) ?_
  by_contra hb
  push Not at hb
  refine hbu (subset_of_openMap (D := {c ∈ K | ‖lam c‖ ≤ 1}) hu hv hcu h0 hδ hopen (hlK.norm.preimage_isClosed_of_isClosed hKcl isClosed_Iic)
    (fun c hc => hKr c hc.1) (hlK.mono fun c hc => hc.1) (fun c hc => hc.2)
    (fun c hc => ⟨fun h => by rw [← hσS c hc.2]; exact h.2, fun h => by rw [← hσS c hc.2] at h; exact ⟨hsmall c hc.1 h, h⟩⟩)
    (fun c hc e => Subtype.ext (hiso c (hKr c hc.1) e)) (fun c hc hcN _ => ?_) b hbN ⟨hbN.1.le, hb⟩)
  filter_upwards [isOpen_ball.mem_nhds (show (c : ℂ) ∈ ball (c₀ : ℂ) ρ from hcN.1)] with c' h1 h2
  exact ⟨hM c' (ball_subset_ball hρr.le h1) h2, (mem_ball.1 h1).le, h2⟩

/-- A connected open neighbourhood in `M`, as a neighbourhood in the plane. -/
lemma exists_open_of_nhds {N : Set MandelbrotSet} (hNo : IsOpen N) (hNc : IsPreconnected N) {c₀ : MandelbrotSet} (h0 : c₀ ∈ N) {ε : ℝ}
    (hε : ∀ c ∈ N, dist c c₀ < ε) : ∃ U : Set ℂ, IsOpen U ∧ (c₀ : ℂ) ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball (c₀ : ℂ) ε := by
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hNo
  have hcap : O ∩ ball (c₀ : ℂ) ε ∩ MandelbrotSet = Subtype.val '' (Subtype.val ⁻¹' O : Set MandelbrotSet) := by
    ext x; constructor
    · rintro ⟨⟨h2, -⟩, h3⟩; exact ⟨⟨x, h3⟩, h2, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨⟨hc, hε c hc⟩, c.2⟩
  have hc₀ : (c₀ : ℂ) ∈ O ∩ ball (c₀ : ℂ) ε := ⟨h0, hε c₀ h0⟩
  refine ⟨O ∩ ball (c₀ : ℂ) ε, hO.inter isOpen_ball, hc₀, ⟨⟨c₀, hc₀, c₀.2⟩, ?_⟩, inter_subset_right⟩
  rw [hcap]; exact hNc.image _ continuous_subtype_val.continuousOn

/-- The exact period of a continuation is locally constant. -/
lemma eventually_minimalPeriod {ζ : ℂ → ℂ} (hn : 1 ≤ n) (hζ : ContinuousAt ζ c) (hmin : Function.minimalPeriod (fc c) (ζ c) = n)
    (hfix : ∀ᶠ c' in 𝓝 c, (fc c')^[n] (ζ c') = ζ c') :
    ∀ᶠ c' in 𝓝 c, (fc c')^[n] (ζ c') = ζ c' ∧ Function.minimalPeriod (fc c') (ζ c') = n := by
  have h2 : ∀ i ∈ Finset.Ico 1 n, ∀ᶠ c' in 𝓝 c, (fc c')^[i] (ζ c') ≠ ζ c' := fun i hi => by
    have hi := Finset.mem_Ico.1 hi
    have h3 : ContinuousAt (fun c' => (fc c')^[i] (ζ c') - ζ c') c :=
      (ContinuousAt.comp (g := fun q : ℂ × ℂ => (fc q.1)^[i] q.2) (f := fun c' => (c', ζ c')) (continuous_iterate_joint i).continuousAt
        (continuousAt_id.prodMk hζ)).sub hζ
    refine (h3.eventually_ne (sub_ne_zero.2 fun e => ?_)).mono fun c' h => sub_ne_zero.1 h
    have := Function.IsPeriodicPt.minimalPeriod_le (by omega) (show Function.IsPeriodicPt (fc c) i (ζ c) from e)
    omega
  filter_upwards [hfix, (Filter.eventually_all_finset _).2 h2] with c' h3 h4
  have h5 : Function.IsPeriodicPt (fc c') n (ζ c') := h3
  refine ⟨h3, ?_⟩
  by_contra h6
  exact h4 _ (Finset.mem_Ico.2 ⟨h5.minimalPeriod_pos (by omega), lt_of_le_of_ne (h5.minimalPeriod_le (by omega)) h6⟩) Function.iterate_minimalPeriod

/-- The case of the exact period. -/
lemma exists_open_connected_of_minimalPeriod {c₀ z₀ : ℂ} (hn : 1 ≤ n) (hz : (fc c₀)^[n] z₀ = z₀) (hmin : Function.minimalPeriod (fc c₀) z₀ = n)
    (h1 : ‖deriv ((fc c₀)^[n]) z₀‖ = 1) (hroot : ∀ k : ℕ, 1 ≤ k → deriv ((fc c₀)^[n]) z₀ ^ k ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ c₀ ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball c₀ ε := by
  have : CompactSpace MandelbrotSet := isCompact_iff_compactSpace.1 isCompact_mandelbrot
  obtain ⟨ζ, rfl, hζa, hζf⟩ := exists_cycle_continuation hz (by simpa using hroot 1 le_rfl)
  set lam : ℂ → ℂ := fun c => deriv ((fc c)^[n]) (ζ c) with hlam
  have h1 : ‖lam c₀‖ = 1 := h1
  have hper := eventually_minimalPeriod hn hζa.continuousAt hmin hζf
  -- `λ ≠ λ(c₀)` off `c₀`
  have hiso : ∀ᶠ c in 𝓝 c₀, (fc c)^[n] (ζ c) = ζ c → lam c = lam c₀ → c = c₀ := by
    have hf := (finite_multiplier hn (w := lam c₀) (norm_pos_iff.1 (by rw [h1]; exact one_pos))
      (by rw [h1]; exact (one_lt_pow₀ (by norm_num) (by omega)).ne)).subset (sdiff_subset (t := {c₀}))
    filter_upwards [hf.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with c h2 h3 h4
    by_contra h5; exact h2 ⟨⟨ζ c, h3, h4⟩, h5⟩
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 (hζa.eventually_analyticAt.and (hper.and hiso))
  have hopen : ∀ s ⊆ ball c₀ r, IsOpen s → IsOpen (lam '' s) := fun s hs hso =>
    isOpen_image_multiplier hn hr (fun c hc => (H c hc).1) (fun c hc => (H c hc).2.1.1) h1 hs hso
  have hM : ∀ c ∈ ball c₀ r, ‖lam c‖ ≤ 1 → c ∈ MandelbrotSet := fun c hc h =>
    mem_mandelbrot_of_norm_le isOpen_ball hopen (fun c hc h => mem_mandelbrot_of_attracting hn (H c hc).2.1.1 h) hc h
  have hnear : ∀ c ∈ ball c₀ r, ∀ᶠ c' in 𝓝 c, (fc c')^[n] (ζ c') = ζ c' ∧ Function.minimalPeriod (fc c') (ζ c') = n := fun c hc => by
    filter_upwards [isOpen_ball.mem_nhds hc] with c' hc' using (H c' hc').2.1
  set b₀ : MandelbrotSet := ⟨c₀, hM c₀ (mem_ball_self hr) h1.le⟩ with hb₀
  have hσc : ∀ c : MandelbrotSet, (c : ℂ) ∈ ball c₀ r → ContinuousAt (cycleMap ζ n) c := fun c hc =>
    continuousAt_cycleMap (H c hc).1.continuousAt (hnear c hc)
  -- the fibre of `λ(c₀)` is one point
  have hfib : ∀ c : MandelbrotSet, (c : ℂ) ∈ ball c₀ r → cycleMap ζ n c = lam c₀ → c = b₀ := fun c hc e => by
    have h2 := (H c hc).2
    rcases lt_or_ge 1 ‖lam c‖ with h | h
    · obtain ⟨m, hm, h3⟩ := (cycleRoot_cycleMap h h2.1.1 h2.1.2).pow_eq_one c.2 h2.1.1 h
      rw [e] at h3; exact absurd h3 (hroot m hm)
    · rw [cycleMap_of_le h] at e
      exact Subtype.ext (h2.2 h2.1.1 e)
  set ρ := min (r / 2) (ε / 2) with hρd
  have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos hε)
  have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hρε : ρ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ c : MandelbrotSet, dist c b₀ ≤ ρ → dist (cycleMap ζ n c) (lam c₀) < δ → dist c b₀ < ρ := by
    have hK : IsClosed (cycleMap ζ n '' {c : MandelbrotSet | dist c b₀ = ρ}) :=
      ((isClosed_eq (continuous_id.dist continuous_const) continuous_const).isCompact.image_of_continuousOn fun c hc =>
        (hσc c (lt_of_eq_of_lt hc hρr)).continuousWithinAt).isClosed
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hK.isOpen_compl (lam c₀) (by
      rintro ⟨c, hc, e⟩
      have h2 : dist c b₀ = ρ := hc
      rw [hfib c (lt_of_eq_of_lt hc hρr) e, dist_self] at h2
      exact hρ.ne h2)
    exact ⟨δ, hδ, fun c h2 h3 => lt_of_le_of_ne h2 fun h4 => h h3 ⟨c, h4, rfl⟩⟩
  obtain ⟨hNo, hNc⟩ := isPreconnected_of_openMap (lam := lam) (σ := cycleMap ζ n) (c₀ := b₀) hρr hρ hδ h1.le hopen hM
    (fun c hc => (H c hc).2.2 (H c hc).2.1.1) (fun c hc => (analyticAt_multiplier n (H c hc).1).continuousAt.continuousWithinAt)
    (fun c h => cycleMap_of_le h) hσc (fun c hc h => cycleMap_eventually_eq (H c hc).1.continuousAt (hnear c hc) h) hsmall
  have e : cycleMap ζ n b₀ = lam c₀ := cycleMap_of_le (c := b₀) h1.le
  exact exists_open_of_nhds hNo hNc (c₀ := b₀) ⟨(dist_self b₀).trans_lt hρ, (dist_eq_zero.2 e).trans_lt hδ⟩ fun c hc => hc.1.trans hρε

/-- **Small connected neighbourhoods at a parameter with an irrationally indifferent cycle.** -/
theorem exists_open_connected_of_indifferent (hn : 1 ≤ n) (hz : (fc c)^[n] z = z) (h1 : ‖deriv ((fc c)^[n]) z‖ = 1)
    (hroot : ∀ k : ℕ, 1 ≤ k → deriv ((fc c)^[n]) z ^ k ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ c ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball c ε := by
  have hp : Function.IsPeriodicPt (fc c) n z := hz
  obtain ⟨k, hk⟩ := hp.minimalPeriod_dvd
  set d := Function.minimalPeriod (fc c) z with hd
  have hdz : (fc c)^[d] z = z := Function.iterate_minimalPeriod
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hk; omega
  have e : deriv ((fc c)^[n]) z = deriv ((fc c)^[d]) z ^ k := by
    rw [hk, Function.iterate_mul, (HasDerivAt.iterate _ (differentiable_iterate_fc c d _).hasDerivAt hdz k).deriv]
  refine exists_open_connected_of_minimalPeriod (hp.minimalPeriod_pos (by omega)) hdz rfl ?_ (fun i hi h => hroot i hi ?_) hε
  · rw [e, norm_pow] at h1; exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 h1
  · rw [e, ← pow_mul, mul_comm, pow_mul, h, one_pow]

/-- **Lemma T at every parameter with an irrationally indifferent cycle.** -/
theorem nonempty_parameterRealization_of_indifferent (hn : 1 ≤ n) (hz : (fc c)^[n] z = z) (h1 : ‖deriv ((fc c)^[n]) z‖ = 1)
    (hroot : ∀ k : ℕ, 1 ≤ k → deriv ((fc c)^[n]) z ^ k ≠ 1) (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c b) :=
  MLC.Research.nonempty_parameterRealization_of_openBasis (fun _ hε => exists_open_connected_of_indifferent hn hz h1 hroot hε) b

end

end MLC.Quadratic
