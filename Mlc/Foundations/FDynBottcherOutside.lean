import Mlc.Foundations.FDynLogLiftOutside

/-!
# The Böttcher coordinate on `{G_c > G_c(0)}` for `c ∉ M`

Given the logarithm `ℓ` of `1 + c/z²` from `FDynLogLiftOutside` (holomorphic on `U_c`, principal
beyond `farRadius c`) put `Λ(z) = ∑ⱼ 2^{-(j+1)} ℓ(f^j z)` (computed by its partial sums, which
freeze as soon as `f^n z` is beyond `farRadius c`, where the tail is the series of `FDynBottcher`)
and `Φ_c(z) = z · exp Λ(z)`. Then on `U_c`

* `Φ_c` is holomorphic, equals the local coordinate `bottcher c` beyond `farRadius c`;
* `Φ_c (f_c z) = Φ_c(z)²`;
* `log |Φ_c(z)| = G_c(z)`.

The critical value `c` lies in `U_c` for `c ∉ M` (`G_c(c) = 2 G_c(0) > G_c(0)`), which gives the
Douady–Hubbard coordinate `Φ_M(c) = Φ_c(c)` of the parameter plane (next file).
-/

open Complex Filter Topology Metric Set

namespace MLC.Quadratic

noncomputable section

section Outside

variable {c : ℂ} {ℓ : ℂ → ℂ}

lemma norm_orbit_far_of_le {z : ℂ} {n m : ℕ} (hn : farRadius c < ‖orbit c z n‖) (hnm : n ≤ m) :
    farRadius c < ‖orbit c z m‖ := by
  have hR : R c < ‖orbit c z n‖ :=
    lt_of_le_of_lt (le_trans (R_le_big c) (le_max_left _ _)) hn
  have h := norm_orbit_ge_of_norm_ge_R c (orbit c z n) (m - n) hR
  rw [orbit_orbit, Nat.sub_add_cancel hnm] at h
  exact lt_of_lt_of_le hn h

lemma exists_orbit_beyond_far {z : ℂ} (hz : z ∉ K c) : ∃ n, farRadius c < ‖orbit c z n‖ :=
  exists_norm_orbit_gt hz _

lemma Uc_notMem_K {z : ℂ} (hz : z ∈ Uc c) : z ∉ K c := by
  intro hK
  have h0 : green_function c z = 0 := (green_function_eq_zero_iff_mem_K c z).mpr hK
  have h1 := green_function_nonneg c 0
  have h2 : green_function c 0 < green_function c z := hz
  linarith

lemma orbit_mem_Uc {z : ℂ} (hz : z ∈ Uc c) (n : ℕ) : orbit c z n ∈ Uc c := by
  show green_function c 0 < green_function c (orbit c z n)
  rw [green_function_iterate]
  have h0 := green_function_nonneg c 0
  have hz' : green_function c 0 < green_function c z := hz
  have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  nlinarith

open Classical in
/-- The exponent `Λ`: `Epart` at the first time `f^n z` is beyond `farRadius c`. -/
def LamF (c : ℂ) (ℓ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if h : ∃ n, farRadius c < ‖orbit c z n‖ then Epart c ℓ z (Nat.find h) else 0

/-- **The Böttcher coordinate on `U_c`** attached to a logarithm `ℓ`. -/
def bottcherU (c : ℂ) (ℓ : ℂ → ℂ) (z : ℂ) : ℂ := z * Complex.exp (LamF c ℓ z)

lemma Epart_succ_far (hℓ : ∀ z : ℂ, farRadius c < ‖z‖ → ℓ z = Complex.log (1 + c / z ^ 2))
    {z : ℂ} {n : ℕ} (hn : farRadius c < ‖orbit c z n‖) :
    Epart c ℓ z (n + 1) = Epart c ℓ z n := by
  have h1 := bottcherExp_fc (far_subset_dom hn)
  rw [← orbit_succ] at h1
  have h2 := hℓ _ hn
  unfold Epart
  rw [Finset.sum_range_succ, h1, h2]
  ring

lemma Epart_eq_of_le_far (hℓ : ∀ z : ℂ, farRadius c < ‖z‖ → ℓ z = Complex.log (1 + c / z ^ 2))
    {z : ℂ} {n m : ℕ} (hn : farRadius c < ‖orbit c z n‖) (hnm : n ≤ m) :
    Epart c ℓ z m = Epart c ℓ z n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [Epart_succ_far hℓ (norm_orbit_far_of_le hn hm), ih]

lemma LamF_eq (hℓ : ∀ z : ℂ, farRadius c < ‖z‖ → ℓ z = Complex.log (1 + c / z ^ 2)) {z : ℂ}
    {n : ℕ} (hn : farRadius c < ‖orbit c z n‖) : LamF c ℓ z = Epart c ℓ z n := by
  classical
  have h : ∃ n, farRadius c < ‖orbit c z n‖ := ⟨n, hn⟩
  unfold LamF
  rw [dite_eq_left h]
  exact (Epart_eq_of_le_far hℓ (Nat.find_spec h) (Nat.find_min' h hn)).symm

lemma LamF_eq_bottcherExp (hℓ : ∀ z : ℂ, farRadius c < ‖z‖ → ℓ z = Complex.log (1 + c / z ^ 2))
    {z : ℂ} (hz : farRadius c < ‖z‖) : LamF c ℓ z = bottcherExp c z := by
  rw [LamF_eq hℓ (n := 0) (by simpa using hz)]
  simp [Epart]

lemma bottcherU_eq_bottcher (hℓ : ∀ z : ℂ, farRadius c < ‖z‖ → ℓ z = Complex.log (1 + c / z ^ 2))
    {z : ℂ} (hz : farRadius c < ‖z‖) : bottcherU c ℓ z = bottcher c z := by
  unfold bottcherU bottcher
  rw [LamF_eq_bottcherExp hℓ hz]

lemma differentiableOn_Epart_far (hℓd : DifferentiableOn ℂ ℓ (Uc c)) (n : ℕ) :
    DifferentiableOn ℂ (fun z => Epart c ℓ z n)
      {z | z ∈ Uc c ∧ farRadius c < ‖orbit c z n‖} := by
  unfold Epart
  refine DifferentiableOn.add (DifferentiableOn.fun_sum fun j _ => ?_) ?_
  · refine DifferentiableOn.const_mul ?_ _
    exact hℓd.comp (differentiable_orbit c j).differentiableOn (fun z hz => orbit_mem_Uc hz.1 j)
  · exact DifferentiableOn.const_mul ((bottcherExp_differentiableOn c).comp
      (differentiable_orbit c n).differentiableOn
      (fun z (hz : z ∈ {z : ℂ | z ∈ Uc c ∧ farRadius c < ‖orbit c z n‖}) => far_subset_dom hz.2)) _

lemma isOpen_far_at (c : ℂ) (n : ℕ) :
    IsOpen {z : ℂ | z ∈ Uc c ∧ farRadius c < ‖orbit c z n‖} :=
  (isOpen_Uc c).inter (isOpen_lt continuous_const
    (continuous_norm.comp (continuous_orbit c n)))

theorem LamF_differentiableOn (hℓ : ∀ z : ℂ, farRadius c < ‖z‖ → ℓ z = Complex.log (1 + c / z ^ 2))
    (hℓd : DifferentiableOn ℂ ℓ (Uc c)) : DifferentiableOn ℂ (LamF c ℓ) (Uc c) := by
  intro z hz
  obtain ⟨n, hn⟩ := exists_orbit_beyond_far (Uc_notMem_K hz)
  have hWo := isOpen_far_at c n
  have hd := (differentiableOn_Epart_far hℓd n).differentiableAt (hWo.mem_nhds ⟨hz, hn⟩)
  have hev : LamF c ℓ =ᶠ[𝓝 z] fun w => Epart c ℓ w n := by
    filter_upwards [hWo.mem_nhds ⟨hz, hn⟩] with w hw using LamF_eq hℓ hw.2
  exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

theorem bottcherU_differentiableOn (hℓ : ∀ z : ℂ, farRadius c < ‖z‖ → ℓ z = Complex.log (1 + c / z ^ 2))
    (hℓd : DifferentiableOn ℂ ℓ (Uc c)) : DifferentiableOn ℂ (bottcherU c ℓ) (Uc c) :=
  differentiableOn_id.mul (LamF_differentiableOn hℓ hℓd).cexp

/-- The exponent satisfies `Λ(f z) = 2 Λ(z) - ℓ(z)`. -/
lemma LamF_fc (hℓ : ∀ z : ℂ, farRadius c < ‖z‖ → ℓ z = Complex.log (1 + c / z ^ 2)) {z : ℂ}
    (hz : z ∈ Uc c) : LamF c ℓ (fc c z) = 2 * LamF c ℓ z - ℓ z := by
  obtain ⟨n, hn⟩ := exists_orbit_beyond_far (Uc_notMem_K hz)
  have hn1 : farRadius c < ‖orbit c z (n + 1)‖ := norm_orbit_far_of_le hn (Nat.le_succ n)
  have hn' : farRadius c < ‖orbit c (fc c z) n‖ := by rw [orbit_fc]; exact hn1
  rw [LamF_eq hℓ hn', LamF_eq hℓ hn1]
  unfold Epart
  simp only [orbit_fc]
  rw [Finset.sum_range_succ' _ n]
  have e : 2 * ∑ j ∈ Finset.range n, (1 / 2 : ℂ) ^ (j + 1 + 1) * ℓ (orbit c z (j + 1)) =
      ∑ j ∈ Finset.range n, (1 / 2 : ℂ) ^ (j + 1) * ℓ (orbit c z (j + 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [orbit_zero]
  linear_combination (-1 : ℂ) * e

/-- The three properties of `ℓ` used below. -/
structure IsBottcherLogU (c : ℂ) (ℓ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ℓ (Uc c)
  exp_eq : ∀ z ∈ Uc c, Complex.exp (ℓ z) = 1 + c / z ^ 2
  eq_log : ∀ z : ℂ, farRadius c < ‖z‖ → ℓ z = Complex.log (1 + c / z ^ 2)

theorem exists_isBottcherLogU {c : ℂ} (hc : c ∉ MandelbrotSet) : ∃ ℓ, IsBottcherLogU c ℓ := by
  obtain ⟨ℓ, h1, h2, h3⟩ := exists_log_one_add_div_sq_outside hc
  exact ⟨ℓ, ⟨h1, h2, h3⟩⟩

/-- **The functional equation** on `U_c`. -/
theorem bottcherU_fc (h : IsBottcherLogU c ℓ) {z : ℂ} (hz : z ∈ Uc c) :
    bottcherU c ℓ (fc c z) = bottcherU c ℓ z ^ 2 := by
  have hz0 := ne_zero_of_mem_Uc hz
  have hg := one_add_div_sq_ne_zero_of_mem_Uc hz
  have e2 : Complex.exp (2 * LamF c ℓ z) = Complex.exp (LamF c ℓ z) ^ 2 := by
    rw [sq, ← Complex.exp_add]; ring_nf
  have hne2 : z ^ 2 + c ≠ 0 := by
    intro h2
    apply hg
    rw [show 1 + c / z ^ 2 = (z ^ 2 + c) / z ^ 2 by field_simp, h2, zero_div]
  unfold bottcherU
  rw [LamF_fc h.eq_log hz, Complex.exp_sub, h.exp_eq z hz, e2, fc_eq]
  field_simp

lemma fc_mem_Uc {z : ℂ} (hz : z ∈ Uc c) : fc c z ∈ Uc c := orbit_mem_Uc hz 1

lemma bottcherU_orbit (h : IsBottcherLogU c ℓ) {z : ℂ} (hz : z ∈ Uc c) (n : ℕ) :
    bottcherU c ℓ (orbit c z n) = bottcherU c ℓ z ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orbit_succ, bottcherU_fc h (orbit_mem_Uc hz n), ih, ← pow_mul, pow_succ]

lemma bottcherU_ne_zero {z : ℂ} (hz : z ∈ Uc c) : bottcherU c ℓ z ≠ 0 :=
  mul_ne_zero (ne_zero_of_mem_Uc hz) (Complex.exp_ne_zero _)

/-- **The modulus of `Φ_c` is `exp` of the Green function.** -/
theorem log_norm_bottcherU (h : IsBottcherLogU c ℓ) {z : ℂ} (hz : z ∈ Uc c) :
    Real.log ‖bottcherU c ℓ z‖ = green_function c z := by
  obtain ⟨n, hn⟩ := exists_orbit_beyond_far (Uc_notMem_K hz)
  have h1 : Real.log ‖bottcherU c ℓ (orbit c z n)‖ = green_function c (orbit c z n) := by
    rw [bottcherU_eq_bottcher h.eq_log hn]; exact log_norm_bottcher (far_subset_dom hn)
  rw [bottcherU_orbit h hz n, green_function_iterate, norm_pow, Real.log_pow] at h1
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have : ((2 ^ n : ℕ) : ℝ) = 2 ^ n := by push_cast; ring
  rw [this] at h1
  exact mul_left_cancel₀ h2n h1

end Outside

end

end MLC.Quadratic
