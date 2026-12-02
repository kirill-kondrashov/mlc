import Mlc.Foundations.FKoebeDisc
/-!
# The equality case of Bieberbach's theorem

**Theorem `bieberbach_eq`** (Pommerenke, *Univalent functions*, Thm. 1.5; Duren, Thm. 2.2): if
`f ∈ S` and `|a₂| = 2`, then `f` is a rotation of the Koebe function:
`f(z) = z/(1 - αz)²` on `𝔻` with `α = a₂/2`, `|α| = 1`.

Proof: for the exterior map `g(ζ) = ζ + φ(1/ζ)` of the square-root transform, `|b₁| = |a₂|/2 = 1`,
so the area theorem `Σ n|bₙ|² ≤ 1` forces `bₙ = 0` for `n ≥ 2`; also `b₀ = 0` (`g` is odd). Hence
`φ(z) = b₁ z`, `1/q(z) = 1 + b₁ z²` and `f(z²) = z² q(z)² = z²/(1 + b₁ z²)²`.
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology

variable {f : ℂ → ℂ}

/-- **The equality case of Bieberbach's theorem.** -/
theorem bieberbach_eq (hf : IsSchlicht f) (h2 : ‖coeff f 2‖ = 2) :
    ‖coeff f 2 / 2‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, f z = z / (1 - coeff f 2 / 2 * z) ^ 2 := by
  refine ⟨by rw [norm_div, h2]; norm_num, ?_⟩
  obtain ⟨q, hqd, hq00, hq0, hsq, hev⟩ := exists_sqrt_transform hf
  set k : ℂ → ℂ := fun z => (q z)⁻¹ with hk
  set φ := dslope k 0 with hφ
  have hkd : DifferentiableOn ℂ k (ball 0 1) := hqd.inv fun z _ => hq0 z
  have hφd : DifferentiableOn ℂ φ (ball 0 1) :=
    (Complex.differentiableOn_dslope ball_mem_nhds_zero).2 hkd
  have hinj := injOn_extMap_sqrtTransform hf hq00 hq0 hsq hev
  have hb1 : coeff φ 1 = -(coeff f 2 / 2) := coeff_one_dslope_inv_sqrt hf hqd hq00 hq0 hsq hev
  have hb1n : ‖coeff φ 1‖ = 1 := by rw [hb1, norm_neg, norm_div, h2]; norm_num
  -- `φ(0) = 0` since `k` is even
  have hk0 : deriv k 0 = 0 := by
    have hev' : (fun z => k (-z)) =ᶠ[𝓝 0] k := by
      filter_upwards [ball_mem_nhds_zero] with z hz
      simp only [k, hev z hz]
    have h := deriv_comp_neg k 0
    rw [hev'.deriv_eq, neg_zero] at h
    linear_combination h / 2
  have hφ0 : φ 0 = 0 := by rw [hφ, dslope_same, hk0]
  -- the higher coefficients vanish
  have hvan : ∀ j : ℕ, coeff φ (j + 2) = 0 := by
    intro j
    have hA := area_theorem hφd hinj (j + 2)
    have hsub : ({0, j + 1} : Finset ℕ) ⊆ Finset.range (j + 2) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun i : ℕ => ((i : ℝ) + 1) * ‖coeff φ (i + 1)‖ ^ 2)
      (fun i _ _ => by positivity)
    have hne : (0 : ℕ) ≠ j + 1 := by omega
    rw [Finset.sum_pair hne] at hle
    simp only [Nat.cast_zero, zero_add, one_mul, hb1n, one_pow] at hle
    have : ((j + 1 : ℕ) : ℝ) + 1 > 0 := by positivity
    have h0 : ‖coeff φ (j + 1 + 1)‖ ^ 2 ≤ 0 := by
      have := hle.trans hA
      push_cast at this ⊢
      nlinarith [sq_nonneg ‖coeff φ (j + 1 + 1)‖]
    have : ‖coeff φ (j + 2)‖ = 0 := by
      have := sq_nonneg ‖coeff φ (j + 2)‖
      nlinarith [norm_nonneg (coeff φ (j + 2))]
    exact norm_eq_zero.1 this
  -- `φ(z) = b₁ z`
  have hφlin : ∀ z ∈ ball (0 : ℂ) 1, φ z = coeff φ 1 * z := by
    intro z hz
    have hs := hasSum_coeff hφd hz
    have hs' : HasSum (fun n => coeff φ n * z ^ n) (coeff φ 1 * z ^ 1) := by
      refine hasSum_single 1 fun n hn => ?_
      rcases n with _ | _ | j
      · simp [coeff_zero, hφ0]
      · exact absurd rfl hn
      · rw [hvan j, zero_mul]
    rw [hs.unique hs', pow_one]
  -- `1/q(z) = 1 + b₁ z²`
  have hkform : ∀ z ∈ ball (0 : ℂ) 1, k z = 1 + coeff φ 1 * z ^ 2 := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [k, hq00]
    · have := hφlin z hz
      have e : φ z = (k z - k 0) / z := by rw [hφ, dslope_of_ne _ hz0, slope_def_field, sub_zero]
      have hk00 : k 0 = 1 := by simp [k, hq00]
      rw [e, hk00, div_eq_iff hz0] at this
      linear_combination this
  -- `f(z²) = z²/(1 + b₁ z²)²`
  have hfsq : ∀ z ∈ ball (0 : ℂ) 1, f (z ^ 2) = z ^ 2 / (1 + coeff φ 1 * z ^ 2) ^ 2 := by
    intro z hz
    have h1 := sub_smul_dslope f 0 (z ^ 2)
    rw [sub_zero, hf.map_zero, sub_zero, smul_eq_mul, ← hsq z hz] at h1
    have hkz := hkform z hz
    simp only [k] at hkz
    rw [← h1, ← hkz, inv_pow, div_eq_mul_inv, inv_inv]
  intro w hw
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (by norm_num : 0 < 2)
  have hzb : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hw ⊢
    have : ‖z‖ ^ 2 < 1 := by rw [← norm_pow, hz]; exact hw
    nlinarith [norm_nonneg z]
  rw [← hz, hfsq z hzb, hb1]
  ring

end MLC.Foundations.Koebe
