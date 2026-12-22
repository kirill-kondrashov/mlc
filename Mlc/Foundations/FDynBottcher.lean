import Mathlib
import Yoccoz.Quadratic.Complex.Green

/-!
# The Böttcher coordinate of `z² + c` near infinity

For the quadratic polynomial `f_c(z) = z² + c` and `|z| > R(c)` put `z_j = f_c^j(z)` and

  `φ_c(z) = z · exp (∑_{j ≥ 0} 2^{-(j+1)} Log (1 + c / z_j²))`.

(The product `∏ (1 + c/z_j²)^{1/2^{j+1}}` is `lim (z_n)^{1/2^n} / z`.) The logarithms are the principal
ones, defined because `‖c / z_j²‖ < 1/2`.

* **`bottcher_differentiableOn`**: `φ_c` is holomorphic on `{R(c) < |z|}` (uniform convergence on the
  open set, Weierstrass' theorem for series).
* **`bottcher_fc`**: the functional equation `φ_c(f_c z) = φ_c(z)²`.
* **`norm_bottcher_sub_le`**: `‖φ_c(z) - z‖ ≤ 3‖c‖/‖z‖`, so `φ_c(z) / z → 1` at infinity.
* **`log_norm_bottcher`**: `log ‖φ_c(z)‖ = G_c(z)`, the Green function of `K_c` of the library of
  `yoccoz-theorem`: the Böttcher coordinate is the holomorphic function whose modulus is `exp G_c`.

Nothing here is specific to `c ∈ M`; the extension of `φ_c` to the complement of the filled Julia
set (for `c ∈ M`, a conformal isomorphism onto the complement of the closed disc) is the next stage.
-/

namespace MLC.Quadratic

open Complex Filter Topology Metric

noncomputable section

/-- The term `j` of the Böttcher series: `2^{-(j+1)} Log (1 + c / z_j²)`. -/
def bottcherTerm (c z : ℂ) (j : ℕ) : ℂ :=
  (1 / 2 : ℂ) ^ (j + 1) * Complex.log (1 + c / orbit c z j ^ 2)

/-- The exponent of the Böttcher coordinate. -/
def bottcherExp (c z : ℂ) : ℂ := ∑' j, bottcherTerm c z j

/-- **The Böttcher coordinate** of `z ↦ z² + c` near infinity. -/
def bottcher (c z : ℂ) : ℂ := z * Complex.exp (bottcherExp c z)

/-- The domain of the Böttcher coordinate, the complement of the escape disc. -/
def bottcherDom (c : ℂ) : Set ℂ := {z | R c < ‖z‖}

lemma isOpen_bottcherDom (c : ℂ) : IsOpen (bottcherDom c) :=
  isOpen_lt continuous_const continuous_norm

lemma norm_gt_of_mem_dom {c z : ℂ} (hz : z ∈ bottcherDom c) (j : ℕ) :
    R c < ‖orbit c z j‖ :=
  lt_of_lt_of_le hz (norm_orbit_ge_of_norm_ge_R c z j hz)

lemma norm_ge_of_mem_dom {c z : ℂ} (hz : z ∈ bottcherDom c) (j : ℕ) :
    ‖z‖ ≤ ‖orbit c z j‖ :=
  norm_orbit_ge_of_norm_ge_R c z j hz

lemma orbit_fc (c z : ℂ) (j : ℕ) : orbit c (fc c z) j = orbit c z (j + 1) := by
  simp only [orbit, Function.iterate_succ_apply]

lemma fc_mem_dom {c z : ℂ} (hz : z ∈ bottcherDom c) : fc c z ∈ bottcherDom c := by
  have := norm_gt_of_mem_dom hz 1
  simpa [bottcherDom, orbit] using this

/-- On the domain, `‖c / w²‖ ≤ ‖c‖ / ‖w‖²` is below `1/2`. -/
lemma norm_div_sq_le {c w : ℂ} (hw : R c < ‖w‖) : ‖c / w ^ 2‖ ≤ ‖c‖ / ‖w‖ ^ 2 ∧
    ‖c‖ / ‖w‖ ^ 2 < 1 / 2 := by
  have h2 : (2 : ℝ) ≤ R c := R_ge_two c
  have h1 : 1 + ‖c‖ ≤ R c := R_ge_one_plus_c c
  have hw0 : 0 < ‖w‖ := by linarith
  have hsq : 0 < ‖w‖ ^ 2 := by positivity
  refine ⟨by rw [norm_div, norm_pow], ?_⟩
  rw [div_lt_iff₀ hsq]
  nlinarith [norm_nonneg c]

lemma one_add_div_sq_mem_slitPlane {c w : ℂ} (hw : R c < ‖w‖) :
    1 + c / w ^ 2 ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_of_norm_lt_one ?_
  have := norm_div_sq_le hw
  linarith [this.1, this.2]

lemma one_add_div_sq_ne_zero {c w : ℂ} (hw : R c < ‖w‖) : 1 + c / w ^ 2 ≠ 0 :=
  Complex.slitPlane_ne_zero (one_add_div_sq_mem_slitPlane hw)

/-- `‖Log (1 + c / w²)‖ ≤ (3/2) ‖c‖ / ‖w‖²`. -/
lemma norm_log_one_add_div_sq_le {c w : ℂ} (hw : R c < ‖w‖) :
    ‖Complex.log (1 + c / w ^ 2)‖ ≤ 3 / 2 * (‖c‖ / ‖w‖ ^ 2) := by
  have h := norm_div_sq_le hw
  calc ‖Complex.log (1 + c / w ^ 2)‖ ≤ 3 / 2 * ‖c / w ^ 2‖ :=
        Complex.norm_log_one_add_half_le_self (by linarith [h.1, h.2])
    _ ≤ 3 / 2 * (‖c‖ / ‖w‖ ^ 2) := by gcongr; exact h.1

/-- The terms are bounded by a geometric series, uniformly on the domain. -/
lemma norm_bottcherTerm_le {c z : ℂ} (hz : z ∈ bottcherDom c) (j : ℕ) :
    ‖bottcherTerm c z j‖ ≤ (1 / 2 : ℝ) ^ (j + 1) * (3 / 2 * (‖c‖ / ‖z‖ ^ 2)) := by
  unfold bottcherTerm
  rw [norm_mul, norm_pow]
  have hj := norm_gt_of_mem_dom hz j
  have hlog := norm_log_one_add_div_sq_le hj
  have hzj := norm_ge_of_mem_dom hz j
  have hz0 : 0 < ‖z‖ := by linarith [R_ge_two c, (show R c < ‖z‖ from hz)]
  have hmono : ‖c‖ / ‖orbit c z j‖ ^ 2 ≤ ‖c‖ / ‖z‖ ^ 2 := by
    gcongr
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [this]
  gcongr
  linarith

lemma norm_bottcherTerm_le_uniform {c z : ℂ} (hz : z ∈ bottcherDom c) (j : ℕ) :
    ‖bottcherTerm c z j‖ ≤ (1 / 2 : ℝ) ^ (j + 1) * (3 / 2 * (‖c‖ / R c ^ 2)) := by
  refine (norm_bottcherTerm_le hz j).trans ?_
  have hR : 0 < R c := R_pos c
  have hzR : R c < ‖z‖ := hz
  have : ‖c‖ / ‖z‖ ^ 2 ≤ ‖c‖ / R c ^ 2 := by gcongr
  gcongr

lemma summable_bound (c : ℂ) :
    Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * (3 / 2 * (‖c‖ / R c ^ 2)) := by
  have hg : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ((hg.mul_right (3 / 2 * (‖c‖ / R c ^ 2))).mul_left (1 / 2 : ℝ)).congr fun j => ?_
  ring

lemma differentiable_orbit (c : ℂ) (j : ℕ) : Differentiable ℂ (fun z => orbit c z j) := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    have : (fun z => orbit c z (j + 1)) = fun z => (orbit c z j) ^ 2 + c := by
      funext z; simp [orbit_succ, fc]
    rw [this]
    exact (ih.pow 2).add_const c

lemma differentiableOn_bottcherTerm (c : ℂ) (j : ℕ) :
    DifferentiableOn ℂ (fun z => bottcherTerm c z j) (bottcherDom c) := by
  intro z hz
  have hne : orbit c z j ≠ 0 := by
    have := norm_gt_of_mem_dom hz j
    intro h0
    rw [h0, norm_zero] at this
    linarith [R_pos c]
  have h1 : DifferentiableAt ℂ (fun z => orbit c z j) z := (differentiable_orbit c j) z
  have hne2 : orbit c z j ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have h1sq : DifferentiableAt ℂ (fun z => orbit c z j ^ 2) z := h1.pow 2
  have h2 : DifferentiableAt ℂ (fun z => 1 + c / orbit c z j ^ 2) z :=
    (differentiableAt_const (1 : ℂ)).add ((differentiableAt_const c).div h1sq hne2)
  have h3 : DifferentiableAt ℂ (fun z => Complex.log (1 + c / orbit c z j ^ 2)) z :=
    h2.clog (one_add_div_sq_mem_slitPlane (norm_gt_of_mem_dom hz j))
  exact (((differentiableAt_const _).mul h3).differentiableWithinAt)

/-- **The Böttcher exponent is holomorphic on the domain.** -/
theorem bottcherExp_differentiableOn (c : ℂ) :
    DifferentiableOn ℂ (bottcherExp c) (bottcherDom c) :=
  differentiableOn_tsum_of_summable_norm (summable_bound c) (differentiableOn_bottcherTerm c)
    (isOpen_bottcherDom c) fun j _ hz => norm_bottcherTerm_le_uniform hz j

/-- **The Böttcher coordinate is holomorphic on the domain.** -/
theorem bottcher_differentiableOn (c : ℂ) : DifferentiableOn ℂ (bottcher c) (bottcherDom c) :=
  differentiableOn_id.mul ((bottcherExp_differentiableOn c).cexp)


lemma ne_zero_of_mem_dom {c z : ℂ} (hz : z ∈ bottcherDom c) : z ≠ 0 := by
  intro h
  have : R c < ‖z‖ := hz
  rw [h, norm_zero] at this
  linarith [R_pos c]

lemma summable_bottcherTerm {c z : ℂ} (hz : z ∈ bottcherDom c) :
    Summable fun j => bottcherTerm c z j :=
  Summable.of_norm_bounded (summable_bound c) fun j => norm_bottcherTerm_le_uniform hz j

lemma bottcherTerm_fc (c z : ℂ) (j : ℕ) :
    bottcherTerm c (fc c z) j = 2 * bottcherTerm c z (j + 1) := by
  unfold bottcherTerm
  rw [orbit_fc]
  ring

/-- The exponent satisfies `S(f z) = 2 S(z) - Log (1 + c / z²)`. -/
lemma bottcherExp_fc {c z : ℂ} (hz : z ∈ bottcherDom c) :
    bottcherExp c (fc c z) = 2 * bottcherExp c z - Complex.log (1 + c / z ^ 2) := by
  have hs := summable_bottcherTerm hz
  have h0 : bottcherTerm c z 0 = 1 / 2 * Complex.log (1 + c / z ^ 2) := by
    simp [bottcherTerm, orbit]
  have h1 : bottcherExp c z = bottcherTerm c z 0 + ∑' j, bottcherTerm c z (j + 1) :=
    hs.tsum_eq_zero_add
  have h2 : bottcherExp c (fc c z) = 2 * ∑' j, bottcherTerm c z (j + 1) := by
    unfold bottcherExp
    simp_rw [bottcherTerm_fc]
    exact tsum_mul_left
  rw [h2]
  rw [h0] at h1
  linear_combination (-2) * h1

/-- **The functional equation** `φ(z² + c) = φ(z)²`. -/
theorem bottcher_fc {c z : ℂ} (hz : z ∈ bottcherDom c) :
    bottcher c (fc c z) = bottcher c z ^ 2 := by
  have hz0 := ne_zero_of_mem_dom hz
  have hne : 1 + c / z ^ 2 ≠ 0 := one_add_div_sq_ne_zero hz
  have hne2 : z ^ 2 + c ≠ 0 := by
    intro h
    apply hne
    rw [show 1 + c / z ^ 2 = (z ^ 2 + c) / z ^ 2 by field_simp, h, zero_div]
  have e2 : Complex.exp (2 * bottcherExp c z) = Complex.exp (bottcherExp c z) ^ 2 := by
    rw [sq, ← Complex.exp_add]; ring_nf
  unfold bottcher
  rw [bottcherExp_fc hz, Complex.exp_sub, Complex.exp_log hne, e2]
  unfold fc
  field_simp

lemma bottcher_orbit {c z : ℂ} (hz : z ∈ bottcherDom c) (n : ℕ) :
    bottcher c (orbit c z n) = bottcher c z ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : orbit c z n ∈ bottcherDom c := norm_gt_of_mem_dom hz n
    rw [orbit_succ, bottcher_fc hmem, ih, ← pow_mul, pow_succ]

lemma norm_bottcherExp_le {c z : ℂ} (hz : z ∈ bottcherDom c) :
    ‖bottcherExp c z‖ ≤ 3 / 2 * (‖c‖ / ‖z‖ ^ 2) := by
  set K : ℝ := 3 / 2 * (‖c‖ / ‖z‖ ^ 2) with hK
  have hg : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * K) K := by
    have := hasSum_geometric_two.mul_left (1 / 2 * K)
    convert this using 1
    · funext j; ring
    · ring
  exact tsum_of_norm_bounded hg fun j => norm_bottcherTerm_le hz j

/-- **The asymptotics at infinity**: `‖φ(z) - z‖ ≤ 3‖c‖/‖z‖`. -/
theorem norm_bottcher_sub_le {c z : ℂ} (hz : z ∈ bottcherDom c) :
    ‖bottcher c z - z‖ ≤ 3 * ‖c‖ / ‖z‖ := by
  have hzR : R c < ‖z‖ := hz
  have hz0 : 0 < ‖z‖ := by linarith [R_pos c]
  have hq := (norm_div_sq_le (c := c) (w := z) hzR).2
  have hS := norm_bottcherExp_le hz
  have hS1 : ‖bottcherExp c z‖ ≤ 1 := by linarith
  have h2 := Complex.norm_exp_sub_one_le hS1
  have : bottcher c z - z = z * (Complex.exp (bottcherExp c z) - 1) := by
    unfold bottcher; ring
  rw [this, norm_mul]
  calc ‖z‖ * ‖Complex.exp (bottcherExp c z) - 1‖ ≤ ‖z‖ * (2 * (3 / 2 * (‖c‖ / ‖z‖ ^ 2))) := by
        gcongr; linarith
    _ = 3 * ‖c‖ / ‖z‖ := by field_simp

/-- The modulus of the coordinate: `log ‖φ(w)‖ = log ‖w‖ + Re S(w)`. -/
lemma log_norm_bottcher_eq {c w : ℂ} (hw : w ∈ bottcherDom c) :
    Real.log ‖bottcher c w‖ = Real.log ‖w‖ + (bottcherExp c w).re := by
  have hw0 : 0 < ‖w‖ := by linarith [R_pos c, (show R c < ‖w‖ from hw)]
  unfold bottcher
  rw [norm_mul, Complex.norm_exp, Real.log_mul hw0.ne' (Real.exp_pos _).ne', Real.log_exp]

lemma abs_re_bottcherExp_le {c w : ℂ} (hw : w ∈ bottcherDom c) :
    |(bottcherExp c w).re| ≤ 3 / 4 := by
  have hq := (norm_div_sq_le (c := c) (w := w) hw).2
  have hS := norm_bottcherExp_le hw
  calc |(bottcherExp c w).re| ≤ ‖bottcherExp c w‖ := Complex.abs_re_le_norm _
    _ ≤ 3 / 4 := by linarith

/-- **The modulus of the Böttcher coordinate is the exponential of the Green function** of
`K_c`: `log ‖φ_c(z)‖ = G_c(z)` for `‖z‖ > R(c)`. -/
theorem log_norm_bottcher {c z : ℂ} (hz : z ∈ bottcherDom c) :
    Real.log ‖bottcher c z‖ = green_function c z := by
  have hlim : Tendsto (potential_seq c z) atTop (𝓝 (Real.log ‖bottcher c z‖)) := by
    refine tendsto_iff_dist_tendsto_zero.2 ?_
    have hb : Tendsto (fun n : ℕ => 3 / 4 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (3 / 4 : ℝ)
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hb
    have hmem : orbit c z n ∈ bottcherDom c := norm_gt_of_mem_dom hz n
    have hn1 : 1 ≤ ‖orbit c z n‖ := by
      have := (show R c < ‖orbit c z n‖ from hmem); linarith [R_ge_two c]
    have hpot : potential_seq c z n = (1 / 2 ^ n) * Real.log ‖orbit c z n‖ := by
      unfold potential_seq; rw [max_eq_right hn1]
    have hphi : Real.log ‖bottcher c (orbit c z n)‖ = 2 ^ n * Real.log ‖bottcher c z‖ := by
      rw [bottcher_orbit hz, norm_pow, Real.log_pow]; push_cast; ring
    have hsplit := log_norm_bottcher_eq hmem
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have : potential_seq c z n - Real.log ‖bottcher c z‖ =
        (1 / 2 ^ n) * (-(bottcherExp c (orbit c z n)).re) := by
      rw [hpot]
      field_simp
      linarith [hphi, hsplit]
    rw [Real.dist_eq, this, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ n)]
    have := abs_re_bottcherExp_le hmem
    calc 1 / 2 ^ n * |(bottcherExp c (orbit c z n)).re| ≤ 1 / 2 ^ n * (3 / 4) := by gcongr
      _ = 3 / 4 * (1 / 2) ^ n := by rw [one_div_pow]; ring
  have hgreen := green_function_eq_lim c z
  exact tendsto_nhds_unique hlim hgreen


/-! ### Uniqueness of the germ at infinity -/

/-- A number whose iterated squares all stay within `2/7` of `1` is `1`: the principal logarithms
`ℓ_n = Log u^(2^n)` satisfy `ℓ_{n+1} = 2 ℓ_n` (they differ by a multiple of `2πi` of norm below
`2π`), so `ℓ_n = 2^n ℓ_0` is bounded only if `ℓ_0 = 0`. -/
lemma eq_one_of_forall_pow_near {u : ℂ} (h : ∀ n : ℕ, ‖u ^ (2 ^ n) - 1‖ ≤ 2 / 7) : u = 1 := by
  have hne : ∀ n : ℕ, u ^ (2 ^ n) ≠ 0 := fun n h0 => by
    have := h n
    rw [h0] at this
    norm_num at this
  set ℓ : ℕ → ℂ := fun n => Complex.log (u ^ (2 ^ n)) with hℓ
  have hexp : ∀ n, Complex.exp (ℓ n) = u ^ (2 ^ n) := fun n => Complex.exp_log (hne n)
  have hbd : ∀ n, ‖ℓ n‖ ≤ 3 / 7 := fun n => by
    have h1 : ‖u ^ (2 ^ n) - 1‖ ≤ 1 / 2 := (h n).trans (by norm_num)
    have := Complex.norm_log_one_add_half_le_self h1
    rw [add_sub_cancel] at this
    calc ‖ℓ n‖ ≤ 3 / 2 * ‖u ^ (2 ^ n) - 1‖ := this
      _ ≤ 3 / 2 * (2 / 7) := by gcongr; exact h n
      _ = 3 / 7 := by norm_num
  have hstep : ∀ n, ℓ (n + 1) = 2 * ℓ n := fun n => by
    have he : Complex.exp (ℓ (n + 1)) = Complex.exp (2 * ℓ n) := by
      rw [hexp, show (2 : ℂ) * ℓ n = ℓ n + ℓ n by ring, Complex.exp_add, hexp, ← sq,
        ← pow_mul, ← pow_succ]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have hnorm : ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ ≤ 9 / 7 := by
      have : (k : ℂ) * (2 * Real.pi * Complex.I) = ℓ (n + 1) - 2 * ℓ n := by rw [hk]; ring
      rw [this]
      calc ‖ℓ (n + 1) - 2 * ℓ n‖ ≤ ‖ℓ (n + 1)‖ + ‖2 * ℓ n‖ := norm_sub_le _ _
        _ ≤ 3 / 7 + 2 * (3 / 7) := by
          gcongr
          · exact hbd _
          · rw [norm_mul]
            have h2 : ‖(2 : ℂ)‖ = 2 := by simp
            rw [h2]; linarith [hbd n]
        _ = 9 / 7 := by norm_num
    have hk0 : k = 0 := by
      by_contra hk0
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
        exact_mod_cast this
      have h2 : ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ = |(k : ℝ)| * (2 * Real.pi) := by
        rw [norm_mul, Complex.norm_intCast]
        simp [abs_of_pos Real.pi_pos]
      rw [h2] at hnorm
      nlinarith [Real.pi_gt_three]
    rw [hk, hk0]; simp
  have hpow : ∀ n, ℓ n = 2 ^ n * ℓ 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [hstep, ih]; ring
  have hℓ0 : ℓ 0 = 0 := by
    by_contra hne0
    have hpos : 0 < ‖ℓ 0‖ := norm_pos_iff.2 hne0
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖ℓ 0‖) (by norm_num : (1 : ℝ) < 2)
    have := hbd n
    rw [hpow n, norm_mul, norm_pow] at this
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2] at this
    have : 1 < (2 : ℝ) ^ n * ‖ℓ 0‖ := by
      calc (1 : ℝ) = 1 / ‖ℓ 0‖ * ‖ℓ 0‖ := by field_simp
        _ < 2 ^ n * ‖ℓ 0‖ := by gcongr
    linarith
  have := hexp 0
  rw [hℓ0, Complex.exp_zero] at this
  simpa using this.symm

/-- **Uniqueness of the Böttcher coordinate.** A function `ψ` that satisfies the functional equation
`ψ (z² + c) = ψ z ²` and `ψ z / z → 1` at infinity coincides with `φ_c` near infinity (no regularity
of `ψ` is needed). The asymptotics is given as `ε`–`R`. -/
theorem bottcher_unique (c : ℂ) {ψ : ℂ → ℂ} {R₁ : ℝ}
    (hfun : ∀ z : ℂ, R₁ < ‖z‖ → ψ (fc c z) = ψ z ^ 2)
    (hasymp : ∀ ε : ℝ, 0 < ε → ∃ R' : ℝ, ∀ z : ℂ, R' < ‖z‖ → ‖ψ z / z - 1‖ < ε) :
    ∃ R₂ : ℝ, ∀ z : ℂ, R₂ < ‖z‖ → ψ z = bottcher c z := by
  obtain ⟨R', hR'⟩ := hasymp (1 / 8) (by norm_num)
  set R₂ : ℝ := max (max R₁ R') (24 * (1 + ‖c‖)) with hR₂
  have hR₂c : R c < R₂ := by
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    unfold R
    refine max_lt ?_ ?_ <;> nlinarith [norm_nonneg c]
  have hR₂1 : R₁ < R₂ ∨ R₁ = R₂ := lt_or_eq_of_le (le_trans (le_max_left _ _) (le_max_left _ _))
  have key : ∀ w : ℂ, R₂ < ‖w‖ → bottcher c w ≠ 0 ∧ ‖ψ w / bottcher c w - 1‖ ≤ 2 / 7 := by
    intro w hw
    have hwd : w ∈ bottcherDom c := lt_trans hR₂c hw
    have hw24 : 24 * (1 + ‖c‖) < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) hw
    have hw0 : 0 < ‖w‖ := by nlinarith [norm_nonneg c]
    have hwne : w ≠ 0 := norm_pos_iff.1 hw0
    have h1 : ‖ψ w / w - 1‖ < 1 / 8 :=
      hR' w (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hw)
    have h1' : ‖ψ w - w‖ ≤ ‖w‖ / 8 := by
      have : ψ w - w = w * (ψ w / w - 1) := by field_simp
      rw [this, norm_mul]
      calc ‖w‖ * ‖ψ w / w - 1‖ ≤ ‖w‖ * (1 / 8) := by gcongr
        _ = ‖w‖ / 8 := by ring
    have h2 : ‖bottcher c w - w‖ ≤ 3 * ‖c‖ / ‖w‖ := norm_bottcher_sub_le hwd
    have h3 : 3 * ‖c‖ / ‖w‖ ≤ ‖w‖ / 8 := by
      rw [div_le_div_iff₀ hw0 (by norm_num)]
      nlinarith [norm_nonneg c]
    have hφ : 7 / 8 * ‖w‖ ≤ ‖bottcher c w‖ := by
      have := norm_sub_norm_le w (bottcher c w)
      rw [norm_sub_rev] at this
      linarith
    have hφ0 : bottcher c w ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hφ; linarith
    refine ⟨hφ0, ?_⟩
    have hdiff : ‖ψ w - bottcher c w‖ ≤ ‖w‖ / 4 := by
      calc ‖ψ w - bottcher c w‖ = ‖(ψ w - w) - (bottcher c w - w)‖ := by ring_nf
        _ ≤ ‖ψ w - w‖ + ‖bottcher c w - w‖ := norm_sub_le _ _
        _ ≤ ‖w‖ / 4 := by linarith
    have : ψ w / bottcher c w - 1 = (ψ w - bottcher c w) / bottcher c w := by field_simp
    rw [this, norm_div, div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨R₂, fun z hz => ?_⟩
  have hzd : z ∈ bottcherDom c := lt_trans hR₂c hz
  have hR₁₂ : R₁ ≤ R₂ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnorm : ∀ n, R₂ < ‖orbit c z n‖ := fun n => lt_of_lt_of_le hz (norm_ge_of_mem_dom hzd n)
  have hw : ∀ n : ℕ, ψ (orbit c z n) / bottcher c (orbit c z n)
      = (ψ z / bottcher c z) ^ (2 ^ n) := by
    intro n
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      have hmem : orbit c z n ∈ bottcherDom c := norm_gt_of_mem_dom hzd n
      rw [orbit_succ, hfun _ (lt_of_le_of_lt hR₁₂ (hnorm n)), bottcher_fc hmem, ← div_pow, ih,
        ← pow_mul, pow_succ]
  have hu : ψ z / bottcher c z = 1 :=
    eq_one_of_forall_pow_near fun n => by
      rw [← hw n]
      exact (key _ (hnorm n)).2
  exact (div_eq_one_iff_eq (key z hz).1).1 hu

/-! ### Injectivity near infinity -/

lemma R_le_two_mul (c : ℂ) : R c ≤ 2 * (1 + ‖c‖) := by
  unfold R; apply max_le <;> nlinarith [norm_nonneg c]

/-- The derivative of `φ_c(z) - z` is small far away (Cauchy's estimate on the disc of radius
`‖u‖/2`). -/
lemma norm_deriv_bottcher_sub_le {c u : ℂ} (hu : 24 * (1 + ‖c‖) < ‖u‖) :
    ‖deriv (fun v => bottcher c v - v) u‖ ≤ 1 / 2 := by
  set A : ℝ := 1 + ‖c‖ with hA
  have hA1 : 1 ≤ A := by linarith [norm_nonneg c]
  have hu0 : 0 < ‖u‖ := by linarith
  have hRc : R c ≤ 2 * A := R_le_two_mul c
  have hΦ : DifferentiableOn ℂ (fun v => bottcher c v - v) (bottcherDom c) :=
    (bottcher_differentiableOn c).sub differentiableOn_id
  have hsub : closedBall u (‖u‖ / 2) ⊆ bottcherDom c := fun v hv => by
    have h1 : ‖u‖ - ‖u‖ / 2 ≤ ‖v‖ := by
      have := norm_sub_norm_le u v
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hv
      linarith
    show R c < ‖v‖
    linarith
  have hd := hΦ.diffContOnCl_ball hsub
  have hC : ∀ v ∈ sphere u (‖u‖ / 2), ‖bottcher c v - v‖ ≤ 6 * ‖c‖ / ‖u‖ := fun v hv => by
    have hv' : v ∈ bottcherDom c := hsub (sphere_subset_closedBall hv)
    have h1 : ‖u‖ / 2 ≤ ‖v‖ := by
      have := norm_sub_norm_le u v
      rw [mem_sphere, dist_eq_norm, norm_sub_rev] at hv
      linarith
    calc ‖bottcher c v - v‖ ≤ 3 * ‖c‖ / ‖v‖ := norm_bottcher_sub_le hv'
      _ ≤ 3 * ‖c‖ / (‖u‖ / 2) := by
          apply div_le_div_of_nonneg_left (by positivity) (by linarith) h1
      _ = 6 * ‖c‖ / ‖u‖ := by field_simp; ring
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < ‖u‖ / 2) hd hC
  refine this.trans ?_
  have e : 6 * ‖c‖ / ‖u‖ / (‖u‖ / 2) = 12 * ‖c‖ / ‖u‖ ^ 2 := by field_simp; ring
  have h1 : 24 * A * ‖u‖ ≤ ‖u‖ * ‖u‖ := by nlinarith
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg c]

/-- **Injectivity near infinity**: `φ_c` is injective on `{‖z‖ > 48 (1 + ‖c‖)}`. -/
theorem bottcher_injOn (c : ℂ) :
    Set.InjOn (bottcher c) {z | 48 * (1 + ‖c‖) < ‖z‖} := by
  set A : ℝ := 1 + ‖c‖ with hA
  have hA1 : 1 ≤ A := by linarith [norm_nonneg c]
  have hRc : R c ≤ 2 * A := R_le_two_mul c
  intro z hz w hw hzw
  simp only [Set.mem_ofPred_eq] at hz hw
  have hzd : z ∈ bottcherDom c := by show R c < ‖z‖; linarith
  have hwd : w ∈ bottcherDom c := by show R c < ‖w‖; linarith
  have hz0 : 0 < ‖z‖ := by linarith
  have hw0 : 0 < ‖w‖ := by linarith
  have hdist : ‖w - z‖ ≤ 3 * ‖c‖ / ‖z‖ + 3 * ‖c‖ / ‖w‖ := by
    have : w - z = (bottcher c z - z) - (bottcher c w - w) := by rw [hzw]; ring
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add (norm_bottcher_sub_le hzd) (norm_bottcher_sub_le hwd))
  have hsmall : 3 * ‖c‖ / ‖z‖ + 3 * ‖c‖ / ‖w‖ ≤ 1 / 8 := by
    have h1 : 3 * ‖c‖ / ‖z‖ ≤ 1 / 16 := by
      rw [div_le_iff₀ hz0]; nlinarith [norm_nonneg c]
    have h2 : 3 * ‖c‖ / ‖w‖ ≤ 1 / 16 := by
      rw [div_le_iff₀ hw0]; nlinarith [norm_nonneg c]
    linarith
  have hwmem : w ∈ ball z (‖z‖ / 4) := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hconv : Convex ℝ (ball z (‖z‖ / 4)) := convex_ball _ _
  have hΦ : DifferentiableOn ℂ (fun v => bottcher c v - v) (bottcherDom c) :=
    (bottcher_differentiableOn c).sub differentiableOn_id
  have hin : ∀ u ∈ ball z (‖z‖ / 4), 24 * A < ‖u‖ := fun u hu => by
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hu
    have := norm_sub_norm_le z u
    linarith
  have hLip := hconv.norm_image_sub_le_of_norm_deriv_le (f := fun v => bottcher c v - v)
    (C := 1 / 2) (x := z) (y := w)
    (fun u hu => hΦ.differentiableAt
      ((isOpen_bottcherDom c).mem_nhds (show R c < ‖u‖ by linarith [hin u hu])))
    (fun u hu => norm_deriv_bottcher_sub_le (hin u hu)) (mem_ball_self (by linarith)) hwmem
  have hform : bottcher c w - w - (bottcher c z - z) = -(w - z) := by rw [hzw]; ring
  rw [hform, norm_neg] at hLip
  have : ‖w - z‖ = 0 := by linarith [norm_nonneg (w - z)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm


/-- **Böttcher's theorem near infinity** for `f_c(z) = z² + c`. On `{‖z‖ > R(c)}` the function `φ_c`
is holomorphic, satisfies `φ_c(z² + c) = φ_c(z)²`, differs from `z` by at most `3‖c‖/‖z‖`, has the
Green function of `K_c` as the logarithm of its modulus, is injective far away (so a conformal
coordinate at `∞`), and is the only function with the functional equation and `ψ z / z → 1`. -/
theorem bottcher_theorem (c : ℂ) :
    DifferentiableOn ℂ (bottcher c) (bottcherDom c) ∧
    (∀ z ∈ bottcherDom c, bottcher c (fc c z) = bottcher c z ^ 2) ∧
    (∀ z ∈ bottcherDom c, ‖bottcher c z - z‖ ≤ 3 * ‖c‖ / ‖z‖) ∧
    (∀ z ∈ bottcherDom c, Real.log ‖bottcher c z‖ = green_function c z) ∧
    Set.InjOn (bottcher c) {z | 48 * (1 + ‖c‖) < ‖z‖} ∧
    (∀ {ψ : ℂ → ℂ} {R₁ : ℝ}, (∀ z : ℂ, R₁ < ‖z‖ → ψ (fc c z) = ψ z ^ 2) →
      (∀ ε : ℝ, 0 < ε → ∃ R' : ℝ, ∀ z : ℂ, R' < ‖z‖ → ‖ψ z / z - 1‖ < ε) →
      ∃ R₂ : ℝ, ∀ z : ℂ, R₂ < ‖z‖ → ψ z = bottcher c z) :=
  ⟨bottcher_differentiableOn c, fun _ hz => bottcher_fc hz, fun _ hz => norm_bottcher_sub_le hz,
    fun _ hz => log_norm_bottcher hz, bottcher_injOn c, fun hfun hasymp =>
      bottcher_unique c hfun hasymp⟩

end

end MLC.Quadratic
