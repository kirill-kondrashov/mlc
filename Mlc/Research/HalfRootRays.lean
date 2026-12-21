import Mlc.Research.CuspRays
import Mlc.Foundations.FDynRotationPeriod

/-!
# The root `-3/4` of the `1/2`-limb is not a landing point of the rays `1/6`, `1/12`, `5/12`

The images of the parameter rays `1/6`, `1/12`, `5/12` under doubling are the rays `1/3`, `2/3`, which land at
the parabolic parameter `-3/4`. The candidates of `rayAccum_sixth_cases` and `rayAccum_twelfths_cases`
therefore include `-3/4`, and the dynamical argument gives no contradiction there (the dynamical ray `2/3` of
`f_{-3/4}` does land at the parabolic fixed point `-1/2`). This file excludes `-3/4` with wakes and with the
rays of period `3` and `4`.

* `parabolic_four_cases`, `rayAccum_period_four_cases`: a ray of period `4` lands at `1/4`, `-3/4`, `-5/4`,
  a root `1/4 ± i/2` of `16c² - 8c + 5`, or a root of `64c³ + 144c² + 108c + 135 = (4c + 3)³ + 108`.
* `neg_three_quarters_not_mem_rayAccum_period_four`: a ray of period exactly `4` does not land at `-3/4`. It
  would land at a parabolic point of `f_{-3/4}`, which is `-1/2` (`parabolic_four_neg_three_quarters`), where
  the rays `1/3`, `2/3` of period `2` land; all periodic rays at a fixed point have one period
  (`dynRay_periodic_landing_period`). Likewise at the cusp (`quarter_not_mem_rayAccum_period_four`).
* `mem_realSeg_of_land_together`: two rays from both sides of the `1/2`-limb that land together land on the
  real segment `[-3/4, 1/4]` (the wake they bound contains `-3/4` but not `1/4`).
* `sevenths_land_together`: the rays `1/7`, `2/7` land together at a root of `16c² + 4c + 7`.
* `nonrealFour_eq_of`, `period_four_setup`: the four non-real parabolic parameters of period `4` are the
  landing points of the rays `1/15`, `14/15`, `1/5`, `4/5` (the landing points of `1/15` and `1/5` are
  separated by the wake of the rays `1/7`, `2/7`).
* `rayAccum_two_fifths_im`: **the ray `2/5` lands on the real axis** (it lands in the `1/2`-limb, which the
  rays `1/15`, `14/15`, `1/5`, `4/5` avoid). `fifteenths_land_together`: the rays `1/15`, `2/15` land
  together.
* `neg_three_quarters_not_mem_rayAccum_sixth`, `_one_twelfth`, `_five_twelfths`: **the rays `1/6`, `1/12`,
  `5/12` do not land at `-3/4`.** Otherwise the wake of this ray and the ray `1/3` would separate two rays
  that land together: `1/7` and `2/7`, `1/15` and `2/15`, `2/5` and `3/5`.
* `rayAccum_sixth_cases'`, `rayAccum_one_twelfth_cases'`, `rayAccum_five_twelfths_cases'`: the candidate lists
  without the parabolic parameters.

By hand: the classical fact that a preperiodic parameter ray lands at a Misiurewicz parameter
(Douady–Hubbard), in three instances, by elementary wake arguments and explicit elimination. No improvement
on the literature.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

/-! ## Parabolic parameters of period dividing `4` -/

lemma iterate_four_fc (c : ℂ) :
    (fc c)^[4] = fun z => (((z ^ 2 + c) ^ 2 + c) ^ 2 + c) ^ 2 + c := by
  funext z; simp [fc]

lemma hasDerivAt_iterate_four (c z : ℂ) :
    HasDerivAt (fun z : ℂ => (((z ^ 2 + c) ^ 2 + c) ^ 2 + c) ^ 2 + c)
      (2 * (((z ^ 2 + c) ^ 2 + c) ^ 2 + c) * (2 * ((z ^ 2 + c) ^ 2 + c) *
        (2 * (z ^ 2 + c) * (2 * z)))) z := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const c
  have h2 := (h1.pow 2).add_const c
  have h3 := (h2.pow 2).add_const c
  have h4 := (h3.pow 2).add_const c
  convert h4 using 1
  simp only [Nat.cast_ofNat, Pi.pow_apply]
  ring

/-- The equations of a fixed point of `f^4` with multiplier `1`. -/
lemma parabolic_four_eqs {c z : ℂ} (hfix : (fc c)^[4] z = z) (hd : deriv ((fc c)^[4]) z = 1) :
    (((z ^ 2 + c) ^ 2 + c) ^ 2 + c) ^ 2 + c = z ∧
      2 * (((z ^ 2 + c) ^ 2 + c) ^ 2 + c) * (2 * ((z ^ 2 + c) ^ 2 + c) *
        (2 * (z ^ 2 + c) * (2 * z))) = 1 := by
  rw [iterate_four_fc] at hfix hd
  rw [(hasDerivAt_iterate_four c z).deriv] at hd
  exact ⟨hfix, hd⟩

/-- **The parabolic parameters of period dividing `4`**: `1/4`, `-3/4`, `-5/4`, the roots of `16c² - 8c + 5`
(the roots `1/4 ± i/2` of the `1/4`- and `3/4`-bulbs) and of `64c³ + 144c² + 108c + 135`. The fixed points,
the `2`-cycle and the `4`-cycles of `f` are treated separately (`f^4(z) - z` factors accordingly); in each
case a Bezout combination eliminates `z`. -/
theorem parabolic_four_cases {c z : ℂ} (hfix : (fc c)^[4] z = z) (hd : deriv ((fc c)^[4]) z = 1) :
    (4 * c - 1) * (4 * c + 3) * (4 * c + 5) * (16 * c ^ 2 - 8 * c + 5) *
      (64 * c ^ 3 + 144 * c ^ 2 + 108 * c + 135) = 0 := by
  obtain ⟨hF, hG⟩ := parabolic_four_eqs hfix hd
  have hprod : (z ^ 2 - z + c) * ((z ^ 2 + z + c + 1) * (c^6 + 6*c^5*z^2 + 3*c^5 + 15*c^4*z^4 + 12*c^4*z^2
      + c^4*z
      + 3*c^4 + 20*c^3*z^6 + 18*c^3*z^4 + 4*c^3*z^3 + 6*c^3*z^2 + 2*c^3*z + 3*c^3 + 15*c^2*z^8 + 12*c^2*z^6
      + 6*c^2*z^5
      + 3*c^2*z^4 + 4*c^2*z^3 + 5*c^2*z^2 + c^2*z + 2*c^2 + 6*c*z^10 + 3*c*z^8 + 4*c*z^7 + 2*c*z^5 + 4*c*z^4
      + c*z^2
      + 2*c*z + z^12 + z^9 + z^6 + z^3 + 1)) = 0 := by
    linear_combination hF
  rcases mul_eq_zero.1 hprod with hA | hBQ
  · have h : (4 * c - 1) * (4 * c + 3) * (16 * c ^ 2 - 8 * c + 5) = 0 := by
      linear_combination (-256*c^8*z - 1536*c^7*z^3 - 768*c^7*z^2 - 3840*c^6*z^5 - 4352*c^6*z^4 + 768*c^6*z^3
          - 1280*c^6*z^2 + 1296*c^6*z - 5120*c^5*z^7 - 10240*c^5*z^6 + 3328*c^5*z^5 - 3840*c^5*z^4
          + 4960*c^5*z^3
          + 528*c^5*z^2 + 1072*c^5*z - 3840*c^4*z^9 - 12800*c^4*z^8 + 5632*c^4*z^7 - 2816*c^4*z^6
          + 6896*c^4*z^5
          + 3664*c^4*z^4 + 1744*c^4*z^3 + 816*c^4*z^2 + 560*c^4*z - 1536*c^3*z^11 - 8960*c^3*z^10
          + 4608*c^3*z^9
          + 2048*c^3*z^8 + 4160*c^3*z^7 + 6304*c^3*z^6 + 864*c^3*z^5 + 1184*c^3*z^4 + 912*c^3*z^3
          + 560*c^3*z^2
          + 288*c^3*z + 256*c^3 - 256*c^2*z^13 - 3328*c^2*z^12 + 1792*c^2*z^11 + 3840*c^2*z^10 + 1008*c^2*z^9
          + 4000*c^2*z^8 + 288*c^2*z^7 + 448*c^2*z^6 + 416*c^2*z^5 + 864*c^2*z^4 + 80*c^2*z^3 + 288*c^2*z^2
          + 16*c^2*z
          - 512*c*z^14 + 256*c*z^13 + 1792*c*z^12 + 96*c*z^11 + 848*c*z^10 + 112*c*z^9 + 96*c*z^8 + 80*c*z^7
          + 320*c*z^6
          + 64*c*z^5 + 48*c*z^4 + 32*c*z^3 + 16*c*z^2 - 16*c + 256*z^14 + 16*z^13 + 16*z^12 + 16*z^11
          + 16*z^10
          + 16*z^9 + 16*z^8 + 16*z^7 + 16*z^6 + 16*z^5 + 16*z^4 + 16*z^3 + 16*z^2 + 16*z + 16) * hA + (16*c^2
          + 32*c*z - 48*c - 16*z + 15) * hG
    linear_combination (4 * c + 5) * (64 * c ^ 3 + 144 * c ^ 2 + 108 * c + 135) * h
  rcases mul_eq_zero.1 hBQ with hB | hQ
  · have h : (4 * c + 3) * (4 * c + 5) = 0 := by
      linear_combination (-16*c^6*z - 96*c^5*z^3 + 16*c^5*z^2 - 32*c^5*z - 240*c^4*z^5 + 80*c^4*z^4
          - 128*c^4*z^3
          + 16*c^4*z^2 - 16*c^4*z - 320*c^3*z^7 + 160*c^3*z^6 - 192*c^3*z^5 + 32*c^3*z^4 - 16*c^3*z^3
          - 16*c^3*z
          - 240*c^2*z^9 + 160*c^2*z^8 - 128*c^2*z^7 + 32*c^2*z^5 - 16*c^2*z^4 - 32*c^2*z^3 + 16*c^2*z^2
          - 96*c*z^11
          + 80*c*z^10 - 32*c*z^9 - 32*c*z^8 + 48*c*z^7 - 16*c*z^6 - 32*c*z^5 + 32*c*z^4 - 16*c*z^2 + 16*c
          - 16*z^13
          + 16*z^12 - 16*z^10 + 16*z^9 - 16*z^7 + 16*z^6 - 16*z^4 + 16*z^3 - 16*z + 16) * hB + (1) * hG
    linear_combination (4 * c - 1) * (16 * c ^ 2 - 8 * c + 5) *
      (64 * c ^ 3 + 144 * c ^ 2 + 108 * c + 135) * h
  · have h : (4 * c + 5) * (16 * c ^ 2 - 8 * c + 5) * (64 * c ^ 3 + 144 * c ^ 2 + 108 * c + 135) = 0 := by
      linear_combination (-4096*c^9*z - 24576*c^8*z^3 - 12288*c^8*z - 61440*c^7*z^5 - 57344*c^7*z^3
          + 4096*c^7*z^2
          - 4352*c^7*z - 81920*c^6*z^7 - 110592*c^6*z^5 + 16384*c^6*z^4 + 2560*c^6*z^3 + 4096*c^6*z^2
          + 15616*c^6*z
          - 61440*c^5*z^9 - 114688*c^5*z^7 + 24576*c^5*z^6 + 45312*c^5*z^5 + 12288*c^5*z^4 + 66304*c^5*z^3
          - 12032*c^5*z^2
          + 23808*c^5*z - 24576*c^4*z^11 - 69632*c^4*z^9 + 16384*c^4*z^8 + 84992*c^4*z^7 + 16384*c^4*z^6
          + 104960*c^4*z^5
          - 35840*c^4*z^4 + 55296*c^4*z^3 - 12032*c^4*z^2 + 19968*c^4*z - 4096*c^3*z^13 - 24576*c^3*z^11
          + 4096*c^3*z^10
          + 69888*c^3*z^9 + 12288*c^3*z^8 + 77312*c^3*z^7 - 43520*c^3*z^6 + 43264*c^3*z^5 - 15872*c^3*z^4
          + 35840*c^3*z^3
          + 3584*c^3*z - 4096*c^2*z^13 + 27136*c^2*z^11 + 4096*c^2*z^10 + 26880*c^2*z^9 - 23552*c^2*z^8
          + 11776*c^2*z^7
          - 3840*c^2*z^6 + 19712*c^2*z^5 + 3584*c^2*z^3 - 4096*c^2*z^2 - 4096*c^2*z + 256*c^2 + 3840*c*z^13
          + 3840*c*z^11
          - 3840*c*z^10 + 3840*c*z^7 - 3840*c*z^2 - 7440*c*z - 3600*z^3 + 3600) * hQ + (256*c^8 + 1280*c^7*z^2
          + 768*c^7 + 2560*c^6*z^4 + 2816*c^6*z^2 + 272*c^6 + 2560*c^5*z^6 + 4096*c^5*z^4 - 432*c^5*z^2
          + 256*c^5*z
          - 720*c^5 + 1280*c^4*z^8 + 3072*c^4*z^6 - 2400*c^4*z^4 + 512*c^4*z^3 - 2912*c^4*z^2 + 512*c^4*z
          - 1232*c^4
          + 256*c^3*z^10 + 1280*c^3*z^8 - 2912*c^3*z^6 + 256*c^3*z^5 - 3392*c^3*z^4 + 512*c^3*z^3
          - 1456*c^3*z^2
          + 16*c^3*z - 1744*c^3 + 256*c^2*z^10 - 1456*c^2*z^8 - 1440*c^2*z^6 + 256*c^2*z^5 - 736*c^2*z^4
          - 480*c^2*z^3
          - 976*c^2*z^2 - 496*c^2*z - 464*c^2 - 240*c*z^10 - 240*c*z^8 - 240*c*z^5 - 240*c*z^4 - 240*c*z^2
          - 240*c*z
          + 225) * hG
    linear_combination (4 * c - 1) * (4 * c + 3) * h

/-- **The landing point of a ray of period `4`** is `1/4`, `-3/4`, `-5/4`, a root of `16c² - 8c + 5`, or a
root of `64c³ + 144c² + 108c + 135`. -/
theorem rayAccum_period_four_cases {θ : ℝ} {m : ℤ} (hm : (2 : ℝ) ^ 4 * θ = θ + m) {c : ℂ}
    (hc : c ∈ rayAccum θ) :
    c = 1 / 4 ∨ c = -3 / 4 ∨ c = -5 / 4 ∨ 16 * c ^ 2 - 8 * c + 5 = 0 ∨
      64 * c ^ 3 + 144 * c ^ 2 + 108 * c + 135 = 0 := by
  obtain ⟨z, -, hfix, hd⟩ := rayAccum_periodic_parabolic (by norm_num) hm hc
  rcases mul_eq_zero.1 (parabolic_four_cases hfix hd) with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact Or.inl (by linear_combination h / 4)
        · exact Or.inr (Or.inl (by linear_combination h / 4))
      · exact Or.inr (Or.inr (Or.inl (by linear_combination h / 4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- At the cusp the only fixed point of `f^4` with multiplier `1` is `1/2`. -/
lemma parabolic_four_quarter {z : ℂ} (hfix : (fc (1 / 4))^[4] z = z)
    (hd : deriv ((fc (1 / 4))^[4]) z = 1) : z = 1 / 2 := by
  obtain ⟨hF, hG⟩ := parabolic_four_eqs hfix hd
  linear_combination (-z^13/2 - 83*z^12/258 - 691*z^11/516 - 257*z^10/344 - 7655*z^9/4128 - 689*z^8/688
      - 8401*z^7/4128
      - 2557*z^6/2752 - 104095*z^5/66048 - 15277*z^4/22016 - 140075*z^3/132096 - 37253*z^2/88064
      - 163667*z/352256
      - 433/344) * hF + (z^14/32 + 83*z^13/4128 + 1511*z^12/16512 + 427*z^11/8256 + 9553*z^10/66048
      + 5237*z^9/66048
      + 46271*z^8/264192 + 5557*z^7/66048 + 171563*z^6/1056768 + 80269*z^5/1056768 + 556733*z^4/4227072
      + 119291*z^3/2113536
      + 439937*z^2/5636096 + 568281*z/5636096 + 748127/22544384) * hG

/-- At `c = -3/4` the only fixed point of `f^4` with multiplier `1` is the parabolic fixed point `-1/2`. -/
lemma parabolic_four_neg_three_quarters {z : ℂ} (hfix : (fc (-3 / 4))^[4] z = z)
    (hd : deriv ((fc (-3 / 4))^[4]) z = 1) : z = -1 / 2 := by
  obtain ⟨hF, hG⟩ := parabolic_four_eqs hfix hd
  have h : (z + 1 / 2) ^ 2 = 0 := by
    linear_combination (4*z^12/5 + 4*z^11/15 - 19*z^10/5 - 17*z^9/15 + 199*z^8/30 + 41*z^7/30 - 39*z^6/8
        - 17*z^5/120
        + 79*z^4/960 - 403*z^3/960 + 2169*z^2/1280 - 3917*z/3840 - 4/5) * hF + (-z^13/20 - z^12/60
        + 11*z^11/40
        + z^10/12 - 533*z^9/960 - 121*z^8/960 + 149*z^7/320 + 7*z^6/240 + 7*z^5/3072 + 973*z^4/15360
        - 2821*z^3/10240
        + 551*z^2/15360 + 2267*z/16384 - 4817/81920) * hG
  linear_combination pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h

/-! ## The parabolic points at `-3/4` and at the cusp -/

/-- A landing point of a parameter ray is in its accumulation set. -/
lemma mem_rayAccum_of_tendsto {θ : ℝ} {c : ℂ} (h : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c)) :
    c ∈ rayAccum θ := by
  refine mem_iInter.2 fun n => mem_closure_of_tendsto h ?_
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (1 : ℝ) < 1 + 1 / ((n : ℝ) + 1))] with r hr
  exact ⟨r, hr, rfl⟩

/-- The ray `1/3` of `f_{-3/4}` lands at the parabolic fixed point `-1/2`. -/
lemma dynRay_third_neg_three_quarters :
    Tendsto (fun s : ℝ => dynRay (-3 / 4) (1 / 3) s) (𝓝[>] 1) (𝓝 (-1 / 2)) := by
  obtain ⟨z, hz, hfix, hd⟩ := rayAccum_periodic_parabolic (by norm_num) third_periodic
    (mem_rayAccum_of_tendsto paraRay_one_third_lands)
  have hfun : (fc (-3 / 4 : ℂ))^[2] = fun z => (z ^ 2 + -3 / 4) ^ 2 + -3 / 4 := by
    funext z; simp [fc]
  have hder : HasDerivAt (fun z : ℂ => (z ^ 2 + -3 / 4) ^ 2 + -3 / 4) (2 * (z ^ 2 + -3 / 4) * (2 * z)) z := by
    have h1 : HasDerivAt (fun z : ℂ => z ^ 2 + -3 / 4) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).add_const (-3 / 4 : ℂ)
    have h2 := (h1.pow 2).add_const (-3 / 4 : ℂ)
    convert h2 using 1
    simp only [Nat.cast_ofNat]
    ring
  rw [hfun] at hfix hd
  rw [hder.deriv] at hd
  simp only at hfix
  have h : (z + 1 / 2) ^ 2 = 0 := by
    linear_combination (-4/3) * hfix + (z/3) * hd
  have hz2 : z = -1 / 2 := by linear_combination pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h
  rwa [hz2] at hz

lemma not_int_of_three_mul {φ : ℝ} (h : ¬ ∃ n : ℤ, 3 * φ = n) : ¬ ∃ n : ℤ, φ = n := by
  rintro ⟨n, hn⟩
  exact h ⟨3 * n, by rw [hn]; push_cast; ring⟩

/-- **A ray of period exactly `4` does not land at `-3/4`.** Its dynamical ray of `f_{-3/4}` would land at the
parabolic fixed point `-1/2`, where the rays `1/3`, `2/3` of period `2` land. -/
theorem neg_three_quarters_not_mem_rayAccum_period_four {φ : ℚ} {m : ℤ}
    (hm : (2 : ℝ) ^ 4 * φ = φ + m) (h3 : ¬ ∃ n : ℤ, 3 * (φ : ℝ) = n) :
    (-3 / 4 : ℂ) ∉ rayAccum φ := by
  intro hc
  have hM := rayAccum_subset_mandelbrot _ hc
  obtain ⟨z, hz, hfix, hd⟩ := rayAccum_periodic_parabolic (by norm_num) hm hc
  rw [parabolic_four_neg_three_quarters hfix hd] at hz
  have h13 : Tendsto (fun s : ℝ => dynRay (-3 / 4) (((1 / 3 : ℚ)) : ℝ) s) (𝓝[>] 1) (𝓝 (-1 / 2)) := by
    have := dynRay_third_neg_three_quarters
    push_cast
    exact this
  obtain ⟨n, hn⟩ := dynRay_periodic_landing_period hM (by norm_num) (by norm_num)
    (by simp only [fc]; norm_num) (q := 2) (by norm_num) (n₀ := 1) (by push_cast; norm_num) h13
    (p := 4) (by norm_num) hm hz
  exact h3 ⟨n, by linear_combination hn⟩

/-- **A ray of period `4` with a non-integer angle does not land at the cusp.** -/
theorem quarter_not_mem_rayAccum_period_four {φ : ℚ} {m : ℤ} (hm : (2 : ℝ) ^ 4 * φ = φ + m)
    (hφ : ¬ ∃ n : ℤ, (φ : ℝ) = n) : (1 / 4 : ℂ) ∉ rayAccum φ := by
  intro hc
  have hM := rayAccum_subset_mandelbrot _ hc
  obtain ⟨z, hz, hfix, hd⟩ := rayAccum_periodic_parabolic (by norm_num) hm hc
  rw [parabolic_four_quarter hfix hd] at hz
  exact hφ (dynRay_periodic_landing_integer hM (by norm_num) (by norm_num)
    (dynRay_quarter_zero_lands hM) (by norm_num) hm hz)

/-! ## Wakes and the real axis -/

/-- Two rays landing together at `y ≠ c` are not on both sides of a wake with root `c`. -/
lemma not_land_together_across_wake {θ₁ θ₂ φ φ' : ℝ} {c y : ℂ}
    (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 c)) (h₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 c))
    (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) (hφ : θ₁ < φ ∧ φ < θ₂) (hφ' : θ₂ < φ' ∧ φ' < θ₁ + 1)
    (hy : Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 y)) (hy' : Tendsto (paraRay φ') (𝓝[>] 1) (𝓝 y))
    (hyc : y ≠ c) : False :=
  not_mem_wake_of_tendsto_opposite h₁ h₂ h12 h21 hφ' hy' (mem_wake_of_tendsto h₁ h₂ h12 h21 hφ hy hyc)

lemma im_eq_zero_of_mem_realSeg {a b : ℝ} {y : ℂ} (hy : y ∈ (fun t : ℝ => (t : ℂ)) '' Icc a b) :
    y.im = 0 := by
  obtain ⟨t, -, rfl⟩ := hy
  simp

lemma ofReal_re_of_im_eq_zero {x : ℂ} (h : x.im = 0) : ((x.re : ℝ) : ℂ) = x :=
  Complex.ext (by simp) (by simp [h])

lemma neg_two_le_of_ofReal_mem {t : ℝ} (h : (t : ℂ) ∈ MandelbrotSet) : -2 ≤ t := by
  have : t ∈ {x : ℝ | (x : ℂ) ∈ MandelbrotSet} := h
  rw [mandelbrot_real_slice] at this
  exact this.1

/-- **Rays from both sides of the `1/2`-limb land together only on the real segment `[-3/4, 1/4]`**: the
wake they bound contains the landing point `-3/4` of the ray `1/3` but not the landing point `1/4` of the ray
`0`. -/
theorem mem_realSeg_of_land_together {θ₁ θ₂ : ℝ} (h13 : θ₁ < 1 / 3) (h23 : 1 / 3 < θ₂) (h0 : 0 < θ₁)
    (h2 : θ₂ < 1) {y : ℂ} (hy₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 y))
    (hy₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 y)) :
    y ∈ (fun t : ℝ => (t : ℂ)) '' Icc (-3 / 4) (1 / 4) := by
  by_contra hyS
  have h12 : θ₁ < θ₂ := by linarith
  have h21 : θ₂ < θ₁ + 1 := by linarith
  have hr : (-3 / 4 : ℂ) ∈ (fun t : ℝ => (t : ℂ)) '' Icc (-3 / 4) (1 / 4) :=
    ⟨-3 / 4, ⟨le_rfl, by norm_num⟩, by push_cast; ring⟩
  have hq : (1 / 4 : ℂ) ∈ (fun t : ℝ => (t : ℂ)) '' Icc (-3 / 4) (1 / 4) :=
    ⟨1 / 4, ⟨by norm_num, le_rfl⟩, by push_cast; ring⟩
  have hin : (-3 / 4 : ℂ) ∈ wake θ₁ θ₂ y :=
    mem_wake_of_tendsto hy₁ hy₂ h12 h21 ⟨h13, h23⟩ paraRay_one_third_lands (by rintro rfl; exact hyS hr)
  have hout : (1 / 4 : ℂ) ∉ wake θ₁ θ₂ y :=
    not_mem_wake_of_tendsto_opposite hy₁ hy₂ h12 h21 (φ := 1) ⟨h2, by linarith⟩ paraRay_one_lands
  exact not_mem_wake_of_isPreconnected (isPreconnected_realSeg _ _)
    (subset_compl_paraRayGraph (realSeg_subset_mandelbrot (by norm_num) le_rfl) hyS) hq hr hout hin

/-- A real point of `M` left of `-3/4` lies in the wake of the `1/2`-limb. -/
lemma ofReal_mem_halfWake {t : ℝ} (h2 : -2 ≤ t) (ht : t < -3 / 4) : (t : ℂ) ∈ halfWake := by
  by_contra hW
  have hcS : (-3 / 4 : ℂ) ∉ (fun t : ℝ => (t : ℂ)) '' Icc (-2) t := by
    have := ofReal_not_mem_realSeg (a := -2) (b := t) (x := -3 / 4) (Or.inr (by linarith))
    push_cast at this
    exact this
  exact not_mem_wake_of_isPreconnected (isPreconnected_realSeg _ _)
    (subset_compl_paraRayGraph (realSeg_subset_mandelbrot le_rfl (by linarith)) hcS)
    ⟨t, ⟨h2, le_rfl⟩, rfl⟩ ⟨-2, ⟨le_rfl, h2⟩, by push_cast; ring⟩ hW neg_two_mem_halfWake

/-- A ray from outside the `1/2`-limb does not land in its wake. -/
lemma not_mem_halfWake_of_tendsto {φ : ℝ} (hφ : -1 / 3 < φ ∧ φ < 1 / 3) {x : ℂ}
    (hx : Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 x)) : x ∉ halfWake :=
  not_mem_wake_of_tendsto_opposite paraRay_one_third_lands paraRay_two_thirds_lands (by norm_num)
    (by norm_num) (φ := φ + 1) ⟨by linarith, by linarith⟩ (tendsto_paraRay_add_one hx)

/-- The ray of angle `1 - θ` lands at the mirror image of the landing point of the ray `θ`. -/
lemma tendsto_paraRay_one_sub {θ θ' : ℝ} (hθ : 1 - θ = θ') {x : ℂ}
    (h : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 x)) : Tendsto (paraRay θ') (𝓝[>] 1) (𝓝 (conj x)) := by
  rw [← hθ]; exact paraRay_one_sub_tendsto h

/-! ## The rays `1/7` and `2/7` land together -/

lemma im_ne_zero_of_root_seven {x : ℂ} (hx : 16 * x ^ 2 + 4 * x + 7 = 0) : x.im ≠ 0 := by
  intro h0
  rw [← ofReal_re_of_im_eq_zero h0] at hx
  have : 16 * x.re ^ 2 + 4 * x.re + 7 = 0 := by exact_mod_cast hx
  nlinarith [sq_nonneg (8 * x.re + 1)]

/-- **The rays `1/7` and `2/7` land together** at a root of `16c² + 4c + 7`. -/
theorem sevenths_land_together : ∃ r : ℂ, 16 * r ^ 2 + 4 * r + 7 = 0 ∧
    Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r) ∧ Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r) := by
  have hnS : (-7 / 4 : ℂ) ∉ (fun t : ℝ => (t : ℂ)) '' Icc (-3 / 4) (1 / 4) := by
    have := ofReal_not_mem_realSeg (a := -3 / 4) (b := 1 / 4) (x := -7 / 4) (Or.inl (by norm_num))
    push_cast at this
    exact this
  have hc74 : conj (-7 / 4 : ℂ) = -7 / 4 := Complex.conj_eq_iff_im.2 (by norm_num)
  obtain ⟨x₁, hx₁, hl₁⟩ := rayAccum_nonempty_landing (1 / 7)
  have hq7 : (((1 / 7 : ℚ)) : ℝ) = 1 / 7 := by norm_num
  rw [hq7] at hx₁ hl₁
  obtain ⟨x₂, hx₂, hl₂⟩ := rayAccum_nonempty_landing (2 / 7)
  have hq27 : (((2 / 7 : ℚ)) : ℝ) = 2 / 7 := by norm_num
  rw [hq27] at hx₂ hl₂
  have hr₁ : 16 * x₁ ^ 2 + 4 * x₁ + 7 = 0 := by
    rcases rayAccum_period_three_cases (m := 1) (by norm_num) hx₁ with h | h | h
    · subst h; exact absurd hx₁ quarter_not_mem_rayAccum_one_seventh
    · subst h
      have h6 := tendsto_paraRay_one_sub (θ' := 6 / 7) (by norm_num) hl₁
      rw [hc74] at h6
      exact absurd (mem_realSeg_of_land_together (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl₁ h6) hnS
    · exact h
  have hr₂ : 16 * x₂ ^ 2 + 4 * x₂ + 7 = 0 := by
    rcases rayAccum_period_three_cases (m := 2) (by norm_num) hx₂ with h | h | h
    · subst h
      have h' := quarter_not_mem_rayAccum_periodic (φ := 2 / 7) (p := 3) (m := 2) (by norm_num) le_rfl
        (by push_cast; norm_num) ?_
      · rw [hq27] at h'
        exact absurd hx₂ h'
      · rintro ⟨n, hn⟩
        have h1 : (0 : ℤ) < n := by exact_mod_cast (by push_cast at hn; linarith : (0 : ℝ) < n)
        have h2 : n < 1 := by exact_mod_cast (by push_cast at hn; linarith : (n : ℝ) < 1)
        omega
    · subst h; exact absurd hl₂ not_tendsto_paraRay_two_sevenths
    · exact h
  rcases eq_or_eq_conj_of_roots hr₁ hr₂ with h | h
  · exact ⟨x₁, hr₁, hl₁, h ▸ hl₂⟩
  · exfalso
    have h6 := tendsto_paraRay_one_sub (θ' := 6 / 7) (by norm_num) hl₁
    rw [← h] at h6
    exact im_ne_zero_of_root_seven hr₂ (im_eq_zero_of_mem_realSeg
      (mem_realSeg_of_land_together (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl₂ h6))

/-! ## The non-real parabolic parameters of period `4` -/

/-- The non-real parabolic parameters of period `4`: the roots of `16c² - 8c + 5` and the non-real roots of
`64c³ + 144c² + 108c + 135`. -/
def NonrealFour (y : ℂ) : Prop :=
  16 * y ^ 2 - 8 * y + 5 = 0 ∨ (64 * y ^ 3 + 144 * y ^ 2 + 108 * y + 135 = 0 ∧ y.im ≠ 0)

lemma im_ne_zero_of_root_q {x : ℂ} (hx : 16 * x ^ 2 - 8 * x + 5 = 0) : x.im ≠ 0 := by
  intro h0
  rw [← ofReal_re_of_im_eq_zero h0] at hx
  have : 16 * x.re ^ 2 - 8 * x.re + 5 = 0 := by exact_mod_cast hx
  nlinarith [sq_nonneg (4 * x.re - 1)]

lemma NonrealFour.im_ne_zero {y : ℂ} (hy : NonrealFour y) : y.im ≠ 0 := by
  rcases hy with h | ⟨-, h⟩
  · exact im_ne_zero_of_root_q h
  · exact h

lemma sub_conj_ne_zero {x : ℂ} (hx : x.im ≠ 0) : x - conj x ≠ 0 := by
  intro h
  apply hx
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
  linarith

/-- Two roots of `16c² - 8c + 5` are equal or mirror images. -/
lemma eq_or_eq_conj_of_roots_q {x y : ℂ} (hx : 16 * x ^ 2 - 8 * x + 5 = 0)
    (hy : 16 * y ^ 2 - 8 * y + 5 = 0) : y = x ∨ y = conj x := by
  have hc : 16 * conj x ^ 2 - 8 * conj x + 5 = 0 := by
    have := congrArg conj hx
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at this
    exact this
  have hs : x + conj x = 1 / 2 := by
    have : (x - conj x) * (16 * (x + conj x) - 8) = 0 := by linear_combination hx - hc
    have := (mul_eq_zero.1 this).resolve_left (sub_conj_ne_zero (im_ne_zero_of_root_q hx))
    linear_combination this / 16
  have : (y - x) * (y - conj x) = 0 := by linear_combination (hy - hx) / 16 + (x - y) * hs
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h)

/-- Two non-real roots of `64c³ + 144c² + 108c + 135` are equal or mirror images: otherwise, with the mirror
image, they would be three roots of the cubic with a real sum. -/
lemma eq_or_eq_conj_of_roots_cubic {x y : ℂ} (hx : 64 * x ^ 3 + 144 * x ^ 2 + 108 * x + 135 = 0)
    (hy : 64 * y ^ 3 + 144 * y ^ 2 + 108 * y + 135 = 0) (hxi : x.im ≠ 0) (hyi : y.im ≠ 0) :
    y = x ∨ y = conj x := by
  by_contra hne
  simp only [not_or] at hne
  have hc : 64 * conj x ^ 3 + 144 * conj x ^ 2 + 108 * conj x + 135 = 0 := by
    have := congrArg conj hx
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at this
    exact this
  have g1 : 64 * (y ^ 2 + x * y + x ^ 2) + 144 * (y + x) + 108 = 0 := by
    have : (y - x) * (64 * (y ^ 2 + x * y + x ^ 2) + 144 * (y + x) + 108) = 0 := by
      linear_combination hy - hx
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne.1)
  have g2 : 64 * (y ^ 2 + conj x * y + conj x ^ 2) + 144 * (y + conj x) + 108 = 0 := by
    have : (y - conj x) * (64 * (y ^ 2 + conj x * y + conj x ^ 2) + 144 * (y + conj x) + 108) = 0 := by
      linear_combination hy - hc
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne.2)
  have : (x - conj x) * (64 * (y + x + conj x) + 144) = 0 := by linear_combination g1 - g2
  have h3 := (mul_eq_zero.1 this).resolve_left (sub_conj_ne_zero hxi)
  have hy' : y = -9 / 4 - x - conj x := by linear_combination h3 / 64
  apply hyi
  rw [hy']
  simp

/-- A real root of `64c³ + 144c² + 108c + 135 = (4c + 3)³ + 108` is left of `-3/4`. -/
lemma lt_of_root_cubic_real {t : ℝ} (h : 64 * (t : ℂ) ^ 3 + 144 * (t : ℂ) ^ 2 + 108 * t + 135 = 0) :
    t < -3 / 4 := by
  have h' : 64 * t ^ 3 + 144 * t ^ 2 + 108 * t + 135 = 0 := by exact_mod_cast h
  by_contra hle
  have h0 : 0 ≤ 4 * t + 3 := by linarith [not_lt.1 hle]
  have : 64 * t ^ 3 + 144 * t ^ 2 + 108 * t + 135 = (4 * t + 3) ^ 3 + 108 := by ring
  linarith [pow_nonneg h0 3]

/-- **Four landing points fill the non-real parabolic parameters of period `4`**: if `a`, `d` are two of
them, `a ≠ d` and `a ≠ conj d`, then `a`, `conj a`, `d`, `conj d` are all of them. -/
lemma nonrealFour_eq_of {a d y : ℂ} (ha : NonrealFour a) (hd : NonrealFour d) (had : a ≠ d)
    (hadc : a ≠ conj d) (hy : NonrealFour y) : y = a ∨ y = conj a ∨ y = d ∨ y = conj d := by
  have hadc' : d ≠ conj a := fun h => hadc (by rw [h, Complex.conj_conj])
  rcases ha with ha | ⟨ha, hai⟩ <;> rcases hd with hd | ⟨hd, hdi⟩
  · exfalso
    rcases eq_or_eq_conj_of_roots_q ha hd with h | h
    · exact had h.symm
    · exact hadc' h
  · rcases hy with hy | ⟨hy, hyi⟩
    · rcases eq_or_eq_conj_of_roots_q ha hy with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases eq_or_eq_conj_of_roots_cubic hd hy hdi hyi with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · rcases hy with hy | ⟨hy, hyi⟩
    · rcases eq_or_eq_conj_of_roots_q hd hy with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases eq_or_eq_conj_of_roots_cubic ha hy hai hyi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · exfalso
    rcases eq_or_eq_conj_of_roots_cubic ha hd hai hdi with h | h
    · exact had h.symm
    · exact hadc' h

/-- A non-real parabolic parameter of period `4` is not a root of `16c² + 4c + 7`. -/
lemma not_root_seven_of_nonrealFour {y : ℂ} (hy : NonrealFour y) : 16 * y ^ 2 + 4 * y + 7 ≠ 0 := by
  intro h7
  rcases hy with h | ⟨h, -⟩
  · have hy6 : y = -1 / 6 := by linear_combination (h7 - h) / 12
    rw [hy6] at h
    norm_num at h
  · have : (1 : ℂ) = 0 := by
      linear_combination (67/6301 - 48*y/6301) * h + (192*y^2/6301 + 116*y/6301 - 392/6301) * h7
    exact one_ne_zero this

/-- **A ray of period exactly `4` from outside the `1/2`-limb lands at a non-real parabolic parameter of
period `4`**: not at `1/4`, `-3/4` (dynamics), nor at the real candidates left of `-3/4` (they lie in the
wake of the `1/2`-limb). -/
lemma nonrealFour_of_tendsto {φ : ℚ} {m : ℤ} (hm : (2 : ℝ) ^ 4 * φ = φ + m)
    (h3 : ¬ ∃ n : ℤ, 3 * (φ : ℝ) = n)
    (hopp : ∀ x, Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 x) → x ∉ halfWake) {y : ℂ}
    (hy : Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 y)) : NonrealFour y := by
  have hc := mem_rayAccum_of_tendsto hy
  rcases rayAccum_period_four_cases hm hc with h | h | h | h | h
  · rw [h] at hc
    exact absurd hc (quarter_not_mem_rayAccum_period_four hm (not_int_of_three_mul h3))
  · rw [h] at hc
    exact absurd hc (neg_three_quarters_not_mem_rayAccum_period_four hm h3)
  · exfalso
    rw [h] at hy
    have := ofReal_mem_halfWake (t := -5 / 4) (by norm_num) (by norm_num)
    push_cast at this
    exact hopp _ hy this
  · exact Or.inl h
  · by_cases hi : y.im = 0
    · exfalso
      rw [← ofReal_re_of_im_eq_zero hi] at h hy
      exact hopp _ hy (ofReal_mem_halfWake (neg_two_le_of_ofReal_mem (mem_mandelbrot_of_tendsto hy))
        (lt_of_root_cubic_real h))
    · exact Or.inr ⟨h, hi⟩

lemma not_three_mul_int {φ : ℝ} {k : ℤ} (h1 : (k : ℝ) < 3 * φ) (h2 : 3 * φ < k + 1) :
    ¬ ∃ n : ℤ, 3 * φ = n := by
  rintro ⟨n, hn⟩
  have a : k < n := by exact_mod_cast (hn ▸ h1)
  have b : n < k + 1 := by exact_mod_cast (hn ▸ h2)
  omega

lemma tendsto_of_mem_rayAccum_rat' {q : ℚ} {θ : ℝ} (hq : (q : ℝ) = θ) {x : ℂ} (hx : x ∈ rayAccum θ) :
    Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 x) := by
  subst hq
  exact tendsto_of_mem_rayAccum_rat hx

/-- **The landing points of the rays `1/15` and `1/5`** are non-real parabolic parameters of period `4`, and
with their mirror images they are all of them. The rays `1/7`, `2/7` land together at `r`, and the landing
point of the ray `1/5` lies in their wake. -/
theorem period_four_setup : ∃ r a d : ℂ, 16 * r ^ 2 + 4 * r + 7 = 0 ∧
    Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r) ∧ Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r) ∧
    Tendsto (paraRay (1 / 15)) (𝓝[>] 1) (𝓝 a) ∧ Tendsto (paraRay (1 / 5)) (𝓝[>] 1) (𝓝 d) ∧
    NonrealFour a ∧ NonrealFour d ∧
    (∀ y, NonrealFour y → y = a ∨ y = conj a ∨ y = d ∨ y = conj d) := by
  obtain ⟨r, hr, h17, h27⟩ := sevenths_land_together
  obtain ⟨a, -, ha⟩ := rayAccum_nonempty_landing (1 / 15)
  obtain ⟨d, -, hd⟩ := rayAccum_nonempty_landing (1 / 5)
  have haF : NonrealFour a := by
    refine nonrealFour_of_tendsto (m := 1) (by push_cast; norm_num)
      (not_three_mul_int (k := 0) (by push_cast; norm_num) (by push_cast; norm_num)) ?_ ha
    intro x hx
    push_cast at hx
    exact not_mem_halfWake_of_tendsto ⟨by norm_num, by norm_num⟩ hx
  have hdF : NonrealFour d := by
    refine nonrealFour_of_tendsto (m := 3) (by push_cast; norm_num)
      (not_three_mul_int (k := 0) (by push_cast; norm_num) (by push_cast; norm_num)) ?_ hd
    intro x hx
    push_cast at hx
    exact not_mem_halfWake_of_tendsto ⟨by norm_num, by norm_num⟩ hx
  have ha' : Tendsto (paraRay (1 / 15)) (𝓝[>] 1) (𝓝 a) := by
    have : (((1 / 15 : ℚ)) : ℝ) = 1 / 15 := by norm_num
    rwa [this] at ha
  have hd' : Tendsto (paraRay (1 / 5)) (𝓝[>] 1) (𝓝 d) := by
    have : (((1 / 5 : ℚ)) : ℝ) = 1 / 5 := by norm_num
    rwa [this] at hd
  have had : a ≠ d := by
    rintro rfl
    exact not_land_together_across_wake h17 h27 (by norm_num) (by norm_num) (φ := 1 / 5)
      (φ' := 1 / 15 + 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hd'
      (tendsto_paraRay_add_one ha') (fun h => not_root_seven_of_nonrealFour haF (h ▸ hr))
  have hadc : a ≠ conj d := by
    intro h
    have h45 := tendsto_paraRay_one_sub (θ' := 4 / 5) (by norm_num) hd'
    rw [← h] at h45
    exact haF.im_ne_zero (im_eq_zero_of_mem_realSeg
      (mem_realSeg_of_land_together (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha' h45))
  exact ⟨r, a, d, hr, h17, h27, ha', hd', haF, hdF, fun y hy => nonrealFour_eq_of haF hdF had hadc hy⟩

/-- **The ray `2/5` lands on the real axis.** It lands in the wake of the `1/2`-limb, and the non-real
parabolic parameters of period `4` are landing points of the rays `1/15`, `14/15`, `1/5`, `4/5` from outside
this wake. -/
theorem rayAccum_two_fifths_im {x : ℂ} (hx : x ∈ rayAccum (2 / 5)) : x.im = 0 := by
  by_contra hi
  have hl : Tendsto (paraRay (2 / 5)) (𝓝[>] 1) (𝓝 x) :=
    tendsto_of_mem_rayAccum_rat' (q := 2 / 5) (by norm_num) hx
  have hxF : NonrealFour x := by
    rcases rayAccum_period_four_cases (m := 6) (by norm_num) hx with h | h | h | h | h
    · exact absurd (by rw [h]; simp) hi
    · exact absurd (by rw [h]; simp) hi
    · exact absurd (by rw [h]; simp) hi
    · exact Or.inl h
    · exact Or.inr ⟨h, hi⟩
  have hW : x ∈ halfWake :=
    mem_wake_of_tendsto paraRay_one_third_lands paraRay_two_thirds_lands (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ hl (by rintro rfl; exact hi (by simp))
  obtain ⟨r, a, d, -, -, -, ha, hd, -, -, hall⟩ := period_four_setup
  rcases hall x hxF with rfl | rfl | rfl | rfl
  · exact not_mem_halfWake_of_tendsto ⟨by norm_num, by norm_num⟩ ha hW
  · exact not_mem_halfWake_of_tendsto (φ := -1 / 15) ⟨by norm_num, by norm_num⟩
      (by
        have := tendsto_paraRay_one_sub (θ' := 14 / 15) (by norm_num) ha
        refine this.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have := paraRay_add_int (-1 / 15) 1 hs
        rw [show (-1 / 15 : ℝ) + ((1 : ℤ) : ℝ) = 14 / 15 by norm_num] at this
        exact this) hW
  · exact not_mem_halfWake_of_tendsto ⟨by norm_num, by norm_num⟩ hd hW
  · exact not_mem_halfWake_of_tendsto (φ := -1 / 5) ⟨by norm_num, by norm_num⟩
      (by
        have := tendsto_paraRay_one_sub (θ' := 4 / 5) (by norm_num) hd
        refine this.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have := paraRay_add_int (-1 / 5) 1 hs
        rw [show (-1 / 5 : ℝ) + ((1 : ℤ) : ℝ) = 4 / 5 by norm_num] at this
        exact this) hW

/-- **The rays `1/15` and `2/15` land together** (at a non-real parabolic parameter of period `4`). -/
theorem fifteenths_land_together : ∃ a : ℂ, NonrealFour a ∧
    Tendsto (paraRay (1 / 15)) (𝓝[>] 1) (𝓝 a) ∧ Tendsto (paraRay (2 / 15)) (𝓝[>] 1) (𝓝 a) := by
  obtain ⟨r, a, d, hr, h17, h27, ha, hd, haF, hdF, hall⟩ := period_four_setup
  obtain ⟨b, -, hb⟩ := rayAccum_nonempty_landing (2 / 15)
  have hbF : NonrealFour b := by
    refine nonrealFour_of_tendsto (m := 2) (by push_cast; norm_num)
      (not_three_mul_int (k := 0) (by push_cast; norm_num) (by push_cast; norm_num)) ?_ hb
    intro x hx
    push_cast at hx
    exact not_mem_halfWake_of_tendsto ⟨by norm_num, by norm_num⟩ hx
  have hb' : Tendsto (paraRay (2 / 15)) (𝓝[>] 1) (𝓝 b) := by
    have : (((2 / 15 : ℚ)) : ℝ) = 2 / 15 := by norm_num
    rwa [this] at hb
  refine ⟨a, haF, ha, ?_⟩
  rcases hall b hbF with h | h | h | h
  · rwa [h] at hb'
  · exfalso
    have h14 := tendsto_paraRay_one_sub (θ' := 14 / 15) (by norm_num) ha
    rw [← h] at h14
    exact hbF.im_ne_zero (im_eq_zero_of_mem_realSeg
      (mem_realSeg_of_land_together (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb' h14))
  · exfalso
    rw [h] at hb'
    exact not_land_together_across_wake h17 h27 (by norm_num) (by norm_num) (φ := 1 / 5)
      (φ' := 2 / 15 + 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hd
      (tendsto_paraRay_add_one hb') (fun h' => not_root_seven_of_nonrealFour hdF (h' ▸ hr))
  · exfalso
    have h45 := tendsto_paraRay_one_sub (θ' := 4 / 5) (by norm_num) hd
    rw [← h] at h45
    exact hbF.im_ne_zero (im_eq_zero_of_mem_realSeg
      (mem_realSeg_of_land_together (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb' h45))

/-! ## The rays `1/6`, `1/12`, `5/12` do not land at `-3/4` -/

/-- **The ray `1/6` does not land at `-3/4`**: the wake of the rays `1/6`, `1/3` would separate the rays
`2/7` and `1/7`, which land together. -/
theorem neg_three_quarters_not_mem_rayAccum_sixth : (-3 / 4 : ℂ) ∉ rayAccum (1 / 6) := by
  intro hc
  have h6 := tendsto_of_mem_rayAccum_rat' (q := 1 / 6) (by norm_num) hc
  obtain ⟨r, hr, h17, h27⟩ := sevenths_land_together
  exact not_land_together_across_wake h6 paraRay_one_third_lands (by norm_num) (by norm_num) (φ := 2 / 7)
    (φ' := 1 / 7 + 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h27
    (tendsto_paraRay_add_one h17) (by rintro rfl; norm_num at hr)

/-- **The ray `1/12` does not land at `-3/4`**: the wake of the rays `1/12`, `1/3` would separate the rays
`2/15` and `1/15`, which land together. -/
theorem neg_three_quarters_not_mem_rayAccum_one_twelfth : (-3 / 4 : ℂ) ∉ rayAccum (1 / 12) := by
  intro hc
  have h12 := tendsto_of_mem_rayAccum_rat' (q := 1 / 12) (by norm_num) hc
  obtain ⟨a, haF, ha1, ha2⟩ := fifteenths_land_together
  exact not_land_together_across_wake h12 paraRay_one_third_lands (by norm_num) (by norm_num)
    (φ := 2 / 15) (φ' := 1 / 15 + 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ha2
    (tendsto_paraRay_add_one ha1) (by rintro rfl; exact haF.im_ne_zero (by simp))

/-- **The ray `5/12` does not land at `-3/4`**: the wake of the rays `1/3`, `5/12` would separate the rays
`2/5` and `3/5`, which land together on the real axis. -/
theorem neg_three_quarters_not_mem_rayAccum_five_twelfths : (-3 / 4 : ℂ) ∉ rayAccum (5 / 12) := by
  intro hc
  have h5 := tendsto_of_mem_rayAccum_rat' (q := 5 / 12) (by norm_num) hc
  obtain ⟨x, hx, hl⟩ := rayAccum_nonempty_landing (2 / 5)
  have hq : (((2 / 5 : ℚ)) : ℝ) = 2 / 5 := by norm_num
  rw [hq] at hx hl
  have hconj : conj x = x := Complex.conj_eq_iff_im.2 (rayAccum_two_fifths_im hx)
  have h35 := tendsto_paraRay_one_sub (θ' := 3 / 5) (by norm_num) hl
  rw [hconj] at h35
  have hx34 : x ≠ -3 / 4 := by
    rintro rfl
    have := neg_three_quarters_not_mem_rayAccum_period_four (φ := 2 / 5) (m := 6) (by push_cast; norm_num)
      (not_three_mul_int (k := 1) (by push_cast; norm_num) (by push_cast; norm_num))
    rw [hq] at this
    exact this hx
  exact not_land_together_across_wake paraRay_one_third_lands h5 (by norm_num) (by norm_num) (φ := 2 / 5)
    (φ' := 3 / 5) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hl h35 hx34

/-! ## The candidates without the parabolic parameters -/

/-- **The landing point of the ray `1/6`** is `-2` or `±i`. -/
theorem rayAccum_sixth_cases' {c : ℂ} (hc : c ∈ rayAccum (1 / 6)) : c = -2 ∨ c = I ∨ c = -I := by
  rcases rayAccum_sixth_cases hc with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd (h ▸ hc) quarter_not_mem_rayAccum_sixth
  · exact absurd (h ▸ hc) neg_three_quarters_not_mem_rayAccum_sixth

/-- **The landing point of the ray `1/12`** is `-2`, `±i`, or a root of `c³ + c² - c + 1` or of
`c³ + 2c² + 2c + 2`. -/
theorem rayAccum_one_twelfth_cases' {c : ℂ} (hc : c ∈ rayAccum (1 / 12)) :
    c = -2 ∨ c = I ∨ c = -I ∨ c ^ 3 + c ^ 2 - c + 1 = 0 ∨ c ^ 3 + 2 * c ^ 2 + 2 * c + 2 = 0 := by
  rcases rayAccum_one_twelfth_cases hc with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact absurd (h ▸ hc) quarter_not_mem_rayAccum_one_twelfth
  · exact absurd (h ▸ hc) neg_three_quarters_not_mem_rayAccum_one_twelfth

/-- **The landing point of the ray `5/12`** is `-2`, `±i`, or a root of `c³ + c² - c + 1` or of
`c³ + 2c² + 2c + 2`. -/
theorem rayAccum_five_twelfths_cases' {c : ℂ} (hc : c ∈ rayAccum (5 / 12)) :
    c = -2 ∨ c = I ∨ c = -I ∨ c ^ 3 + c ^ 2 - c + 1 = 0 ∨ c ^ 3 + 2 * c ^ 2 + 2 * c + 2 = 0 := by
  rcases rayAccum_five_twelfths_cases hc with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact absurd (h ▸ hc) quarter_not_mem_rayAccum_five_twelfths
  · exact absurd (h ▸ hc) neg_three_quarters_not_mem_rayAccum_five_twelfths

end

end MLC.Quadratic
