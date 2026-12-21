import Mlc.Research.ThirdRaysInWake
import Mlc.Foundations.FDynMisiurewicz
import Mlc.Foundations.FDynSectorPullback
import Mlc.Foundations.FDynSideClopen
import Mlc.Foundations.FFormIterate

/-!
# The data `SideData` of the next level from the side of the previous one

Put `θ_n = 1/2 - 1/(3 · 2^n)`: `3/8 < θ_n < 1/2` for `n ≥ 2`, `2θ_n - 1/2 = θ_{n-1}`, `3/2 - 2θ_n = 1 - θ_{n-1}`, and
the images of `θ_n`, `1 - θ_n` under `n` doublings are `2/3`, `1/3` modulo `1`, of period `2`.

* `misiurewiczTail n` is the finite set of parameters `c` with `f_c^{k+2}(c) = f_c^k(c)` for some `k ≤ n`
  (`finite_misiurewiczTail`).
* `ne_and_deriv_ne_of_fixed_image`: off that set, a point `w` with `f_c^n(w)` fixed is neither `c` nor precritical.
* `sideData_of_sideIn`: for `c ∈ M` off the tail, with the rays `1/3`, `2/3` landing at a repelling fixed point
  (`third_rays_repelling_of_mem_closure_wake`) and `c` on the side of the pair `θ_{n-1}, 1 - θ_{n-1}` that contains
  the angles between them, the parameter `c` carries `SideData θ_n (1 - θ_n)`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-- The angle `θ_n = 1/2 - 1/(3 · 2^n)`. -/
def thetaN (n : ℕ) : ℝ := 1 / 2 - 1 / (3 * 2 ^ n)

/-- The parameters at which the critical value is, after at most `n` steps, on a cycle of period dividing `2`. -/
def misiurewiczTail (n : ℕ) : Set ℂ := {c : ℂ | ∃ k ≤ n, (fc c)^[k + 2] c = (fc c)^[k] c}

lemma finite_misiurewiczTail (n : ℕ) : (misiurewiczTail n).Finite := by
  have : misiurewiczTail n = ⋃ k ∈ Finset.range (n + 1), {c : ℂ | (fc c)^[k + 2] c = (fc c)^[k] c} := by
    ext c
    simp [misiurewiczTail]
  rw [this]
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => finite_misiurewicz k (by norm_num)

/-- A point whose `n`-th image is a fixed point is neither the critical value nor precritical, unless `c` is in the
finite tail. -/
lemma ne_and_deriv_ne_of_fixed_image {c w z : ℂ} {n : ℕ} (hfz : fc c z = z) (hw : (fc c)^[n] w = z)
    (hc : c ∉ misiurewiczTail n) : c ≠ w ∧ deriv ((fc c)^[n]) w ≠ 0 := by
  have hstab : ∀ k : ℕ, (fc c)^[k] c = z → (fc c)^[k + 2] c = (fc c)^[k] c := by
    intro k hk
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hk, hfz, hfz]
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact hc ⟨n, le_rfl, hstab n hw⟩
  · intro hd
    obtain ⟨j, hj, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c w n).1 hd
    have h1 := MLC.Foundations.Form.iterate_eq_of_critical c w hj.le h0
    refine hc ⟨n - j - 1, by omega, hstab _ ?_⟩
    rw [hw, show n - j = (n - j - 1) + 1 by omega, Function.iterate_succ_apply] at h1
    have h0c : fc c 0 = c := by simp [fc]
    rw [h0c] at h1
    exact h1.symm

lemma thetaN_bounds {n : ℕ} (hn : 2 ≤ n) : 3 / 8 < thetaN n ∧ thetaN n < 1 / 2 := by
  have h4 : (4 : ℝ) ≤ 2 ^ n := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hpos : 0 < 1 / (3 * (2 : ℝ) ^ n) := by positivity
  have hle : 1 / (3 * (2 : ℝ) ^ n) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  unfold thetaN
  constructor <;> linarith

lemma two_mul_thetaN_sub (n : ℕ) :
    2 * thetaN (n + 1) - 1 / 2 = thetaN n ∧ 3 / 2 - 2 * thetaN (n + 1) = 1 - thetaN n := by
  have : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
  unfold thetaN
  rw [this]
  have h : (0 : ℝ) < 2 ^ n := by positivity
  constructor <;> field_simp <;> ring

/-- `SideData` of the pair `θ_n`, `1 - θ_n` at a parameter of `M` off the tail, from the landing of the rays
`1/3`, `2/3` at a repelling fixed point and from the side of `c` in the previous pair. -/
theorem sideData_of_sideIn {n : ℕ} (hn : 2 ≤ n) {c : ℂ} (hc : c ∈ MandelbrotSet)
    (hcZ : c ∉ misiurewiczTail n)
    (hthird : ∃ z, Tendsto (fun s : ℝ => dynRay c (1 / 3) s) (𝓝[>] 1) (𝓝 z) ∧
      Tendsto (fun s : ℝ => dynRay c (2 / 3) s) (𝓝[>] 1) (𝓝 z) ∧ fc c z = z ∧
      1 < ‖deriv ((fc c)^[2]) z‖)
    (hS : SideIn (2 * thetaN n - 1 / 2) (3 / 2 - 2 * thetaN n) (2 * thetaN n - 1 / 2)
      (3 / 2 - 2 * thetaN n) c) :
    SideData (thetaN n) (1 - thetaN n) c := by
  obtain ⟨z, h13, h23, hfz, hrep⟩ := hthird
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h38, h12⟩ := thetaN_bounds hn
  have hθ : thetaN (m + 1) = 1 / 2 - 1 / (3 * 2 ^ (m + 1)) := rfl
  have hx : (2 : ℝ) ^ (m + 1) * thetaN (m + 1) = 2 / 3 + ((2 ^ m - 1 : ℤ) : ℝ) := by
    rw [hθ]; push_cast; field_simp; ring
  have hy : (2 : ℝ) ^ (m + 1) * (1 - thetaN (m + 1)) = 1 / 3 + ((2 ^ m : ℤ) : ℝ) := by
    rw [hθ]; push_cast; field_simp; ring
  have hm₁ : (2 : ℝ) ^ 2 * (2 ^ (m + 1) * thetaN (m + 1)) =
      2 ^ (m + 1) * thetaN (m + 1) + ((3 * 2 ^ m - 1 : ℤ) : ℝ) := by
    rw [hθ]; push_cast; field_simp; ring
  have hm₂ : (2 : ℝ) ^ 2 * (2 ^ (m + 1) * (1 - thetaN (m + 1))) =
      2 ^ (m + 1) * (1 - thetaN (m + 1)) + ((3 * 2 ^ m + 1 : ℤ) : ℝ) := by
    rw [hθ]; push_cast; field_simp; ring
  have hz₁ : Tendsto (fun s : ℝ => dynRay c (2 ^ (m + 1) * thetaN (m + 1)) s) (𝓝[>] 1) (𝓝 z) := by
    rw [hx]
    refine h23.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (dynRay_add_int c _ _ (by linarith [show (1 : ℝ) < s from hs])).symm
  have hz₂ : Tendsto (fun s : ℝ => dynRay c (2 ^ (m + 1) * (1 - thetaN (m + 1))) s) (𝓝[>] 1) (𝓝 z) := by
    rw [hy]
    refine h13.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (dynRay_add_int c _ _ (by linarith [show (1 : ℝ) < s from hs])).symm
  obtain ⟨w, hw₁, hw₂⟩ := exists_land_together_of_sideIn hc h38 h12 (k := m + 1) (p := 2) (by norm_num)
    hm₁ hm₂ hS
  have hfw := iterate_landing hc (m + 1) hw₁ hz₁
  obtain ⟨hne, hd⟩ := ne_and_deriv_ne_of_fixed_image hfz hfw hcZ
  exact ⟨z, w, m + 1, 2, _, _, by norm_num, hm₁, hm₂, hz₁, hz₂, hrep, hw₁, hw₂, hd, hne⟩

end

end MLC.Quadratic
