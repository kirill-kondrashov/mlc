import Mlc.Research.LevelGeometry
import Yoccoz.Quadratic.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Critical points and critical values of the iterates of `z² + c`; the phase–parameter map

For `f = f_c : z ↦ z² + c` (`MLC.Quadratic.fc`) this file proves:

* `hasDerivAt_iterate_fc`: the chain rule `(f^q)'(z) = ∏_{j<q} 2 f^j(z)`;
* `deriv_iterate_fc_eq_zero_iff`: `z` is a critical point of `f^q` iff `f^j(z) = 0` for some
  `j < q`;
* `criticalValues_iterate_fc`: the critical values of `f^q : ℂ → ℂ` are exactly the points
  `f^i(0)`, `1 ≤ i ≤ q`; `criticalValue_of_mem`: for any set `Λ`, the critical values of `f^q` on
  `Λ` are among the `f^{q-j}(0)` with `0 ∈ f^j(Λ)`;
* `deriv_iterate_ne_zero_of_avoids`: if `0 ∉ f^j(Λ)` for all `j < q` (the pull-back after the last
  return through `0`), then `f^q` has no critical point on `Λ`, so it is a local diffeomorphism
  there (`hasStrictDerivAt_iterate_fc`);
* `differentiable_phaseParameter` (leaf V.6.3.1.2.3.1 / V.6.3.2.1.1): the phase–parameter map
  `Φ_l(c) = f_c^l(c)` is a polynomial in `c`, hence entire;
* `virtualComparison_of_degree_bound` (leaf V.6.3.2.3): the assembly of the comparison of
  Lemma VT from moduli bounds `mod(virtual level k) ≤ d_k · mod(parameter annulus k)` with
  `d_k ≤ D`.

Not proved: the degree `2^κ` of `f^q : Λ' → B'` as a proper map (Mathlib has no degree of a proper
holomorphic map), the global injectivity of `f^q` on a pull-back without critical points, and the
moduli bounds `mod ≤ d_k · mod` themselves.
-/

namespace MLC.Foundations.Form

open Finset MLC.Quadratic

noncomputable section

lemma hasDerivAt_fc (c w : ℂ) : HasDerivAt (fc c) (2 * w) w := by
  have h := (hasDerivAt_pow 2 w).add_const c
  have e : fc c = fun x => x ^ 2 + c := rfl
  rw [e]
  convert h using 1
  norm_num

/-- **The chain rule for the iterates**: `(f_c^q)'(z) = ∏_{j<q} 2 f_c^j(z)`. -/
theorem hasDerivAt_iterate_fc (c z : ℂ) (q : ℕ) :
    HasDerivAt ((fc c)^[q]) (∏ j ∈ range q, 2 * (fc c)^[j] z) z := by
  induction q with
  | zero => simpa using hasDerivAt_id z
  | succ q ih =>
    rw [Function.iterate_succ', prod_range_succ, mul_comm]
    exact (hasDerivAt_fc c _).comp z ih

theorem deriv_iterate_fc (c z : ℂ) (q : ℕ) :
    deriv ((fc c)^[q]) z = ∏ j ∈ range q, 2 * (fc c)^[j] z :=
  (hasDerivAt_iterate_fc c z q).deriv

/-- **Critical points of `f^q`**: `(f^q)'(z) = 0` iff `f^j(z) = 0` for some `j < q`. -/
theorem deriv_iterate_fc_eq_zero_iff (c z : ℂ) (q : ℕ) :
    deriv ((fc c)^[q]) z = 0 ↔ ∃ j < q, (fc c)^[j] z = 0 := by
  rw [deriv_iterate_fc, prod_eq_zero_iff]
  simp

/-- A critical point of `f^q` passing through `0` at time `j` has the critical value `f^{q-j}(0)`. -/
theorem iterate_eq_of_critical (c z : ℂ) {q j : ℕ} (hj : j ≤ q) (h0 : (fc c)^[j] z = 0) :
    (fc c)^[q] z = (fc c)^[q - j] 0 := by
  rw [show q = (q - j) + j by omega, Function.iterate_add_apply, h0, Nat.add_sub_cancel]

/-- Every point has a preimage under every iterate (`f_c` is onto `ℂ`). -/
lemma exists_iterate_eq (c w : ℂ) (j : ℕ) : ∃ z, (fc c)^[j] z = w := by
  induction j generalizing w with
  | zero => exact ⟨w, rfl⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (w - c) (by norm_num : 0 < 2)
    obtain ⟨z, hz⟩ := ih u
    refine ⟨z, ?_⟩
    rw [Function.iterate_succ_apply', hz, fc, hu]
    ring

/-- **The critical values of `f_c^q : ℂ → ℂ` are `f_c^i(0)`, `1 ≤ i ≤ q`.** -/
theorem criticalValues_iterate_fc (c : ℂ) (q : ℕ) :
    {w | ∃ z, deriv ((fc c)^[q]) z = 0 ∧ (fc c)^[q] z = w} =
      (fun i => (fc c)^[i] 0) '' Set.Icc 1 q := by
  ext w
  simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_Icc, deriv_iterate_fc_eq_zero_iff]
  constructor
  · rintro ⟨z, ⟨j, hj, h0⟩, rfl⟩
    exact ⟨q - j, ⟨by omega, by omega⟩, (iterate_eq_of_critical c z hj.le h0).symm⟩
  · rintro ⟨i, ⟨hi1, hiq⟩, rfl⟩
    obtain ⟨z, hz⟩ := exists_iterate_eq c 0 (q - i)
    refine ⟨z, ⟨q - i, by omega, hz⟩, ?_⟩
    rw [iterate_eq_of_critical c z (by omega) hz]
    congr 1
    omega

/-- **Critical values on a set `Λ`**: a critical value of `f^q` on `Λ` is `f^{q-j}(0)` for a time
`j < q` with `0 ∈ f^j(Λ)`. -/
theorem criticalValue_of_mem (c : ℂ) (Λ : Set ℂ) (q : ℕ) {z : ℂ} (hz : z ∈ Λ)
    (hcrit : deriv ((fc c)^[q]) z = 0) :
    ∃ j < q, (0 : ℂ) ∈ (fc c)^[j] '' Λ ∧ (fc c)^[q] z = (fc c)^[q - j] 0 := by
  obtain ⟨j, hj, h0⟩ := (deriv_iterate_fc_eq_zero_iff c z q).1 hcrit
  exact ⟨j, hj, ⟨z, hz, h0⟩, iterate_eq_of_critical c z hj.le h0⟩

/-- **No critical points after the last return through `0`**: if `0 ∉ f^j(Λ)` for every `j < q`,
then `f^q` has no critical point on `Λ`. -/
theorem deriv_iterate_ne_zero_of_avoids (c : ℂ) (Λ : Set ℂ) (q : ℕ)
    (h : ∀ j < q, (0 : ℂ) ∉ (fc c)^[j] '' Λ) {z : ℂ} (hz : z ∈ Λ) :
    deriv ((fc c)^[q]) z ≠ 0 := by
  intro hcrit
  obtain ⟨j, hj, h0, -⟩ := criticalValue_of_mem c Λ q hz hcrit
  exact h j hj h0

/-- The iterates are polynomial maps, so their derivative is strict; with a nonzero derivative
`f^q` is a local diffeomorphism (inverse function theorem). -/
theorem hasStrictDerivAt_iterate_fc (c z : ℂ) (q : ℕ) :
    HasStrictDerivAt ((fc c)^[q]) (∏ j ∈ range q, 2 * (fc c)^[j] z) z := by
  induction q with
  | zero => simpa using hasStrictDerivAt_id z
  | succ q ih =>
    rw [Function.iterate_succ', prod_range_succ, mul_comm]
    have hf : HasStrictDerivAt (fc c) (2 * (fc c)^[q] z) ((fc c)^[q] z) := by
      have h := (hasStrictDerivAt_pow 2 ((fc c)^[q] z)).add_const c
      show HasStrictDerivAt (fun x => x ^ 2 + c) _ _
      convert h using 1
      norm_num
    exact hf.comp z ih

/-- **The phase–parameter map is entire**: `Φ_l(c) = f_c^l(c)` is a polynomial in `c`. -/
theorem differentiable_phaseParameter (l : ℕ) :
    Differentiable ℂ (fun c : ℂ => (fc c)^[l] c) := by
  have key : ∀ l : ℕ, Differentiable ℂ (fun c : ℂ => (fc c)^[l] c) ∧
      ∀ w : ℂ → ℂ, Differentiable ℂ w → Differentiable ℂ (fun c => (fc c)^[l] (w c)) := by
    intro l
    induction l with
    | zero => exact ⟨differentiable_id, fun w hw => by simpa using hw⟩
    | succ l ih =>
      refine ⟨?_, fun w hw => ?_⟩
      · have := ih.2 (fun c => c) differentiable_id
        simp only [Function.iterate_succ_apply']
        simpa [fc] using (this.fun_pow 2).add differentiable_id
      · have := ih.2 w hw
        simp only [Function.iterate_succ_apply']
        simpa [fc] using (this.fun_pow 2).add differentiable_id
  exact (key l).1

open MeasureTheory ENNReal MLC.Research in
/-- **Assembly of the comparison of Lemma VT from bounded degrees.** If, under the hypotheses of
`LevelGeometry.VirtualComparison`, the modulus of each virtual level is at most `d_k` times the
width of the loops of the `k`-th annulus of a parameter nest, with `d_k ≤ D`, then the comparison
holds with the constant `K_d = D`, and the virtual transfer follows. -/
theorem virtualComparison_of_degree_bound (LG : LevelGeometry) (D : ℕ) (hD : 0 < D)
    (h : ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
      LG.toGeometry.IsVirtual c → ∀ (B : ℝ), 0 < B →
        (∃ T, LG.toGeometry.vtower c = some T ∧ ∀ k, T.width k ≤ B) →
          ∃ L : LevelTower, LG.vlevels c = some L ∧
            ∃ (N : ConnectedNest MLC.Quadratic.MandelbrotSet c) (d : ℕ → ℕ), (∀ k, d k ≤ D) ∧
              ∀ k, L.modulus k ≤ (d k : ℝ≥0∞) * extWidth volume (N.loops k)) :
    LG.VirtualComparison ∧ LG.toGeometry.VirtualTransfer := by
  have hcmp : LG.VirtualComparison := by
    intro c hc hi hv B hB hbound
    obtain ⟨L, hL, N, d, hd, hmod⟩ := h c hc hi hv B hB hbound
    refine ⟨L, hL, N, D, by exact_mod_cast hD, fun k => (hmod k).trans ?_⟩
    gcongr
    rw [ENNReal.ofReal_natCast]
    exact_mod_cast hd k
  exact ⟨hcmp, LG.virtualTransfer hcmp⟩

end

end MLC.Foundations.Form
