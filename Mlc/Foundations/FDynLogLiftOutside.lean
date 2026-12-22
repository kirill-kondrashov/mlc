import Mlc.Foundations.FDynGreenLevel
import Mlc.Foundations.FDynPullbackConnected

/-!
# A logarithm of `1 + c/z²` on `{G_c > G_c(0)}` for `c ∉ M`

For `c ∈ M` the filled Julia set is connected and `FDynBottcherGlobal` builds the logarithm of
`1 + c/z² = (z²+c)/z²` on its complement. For `c ∉ M` the filled Julia set is a Cantor set; the
largest region on which `φ_c` continues is `U_c = {G_c > G_c(0)}`, bounded by the figure eight
through the critical point.

* `U_c` is connected (`FDynGreenLevel`).
* The three points `0, ±√-c` (the zero and the poles of `(z²+c)/z²`) lie outside `U_c`.
* A loop `κ ⊂ U_c` is compact, so `G_c ≥ t' > t = G_c(0)` on it. For `N` large the sets
  `{z | ‖f_cᴺ z‖ ≤ r}` with `r = max (48 (1+‖c‖)) (exp (2ᴺ t) + 1)` are compact connected
  (`isPreconnected_orbit_preimage`, because `f_c^j(c)` lies in the ball for `j < N`), contain
  `0` and `±√-c`, and miss `κ`. So `κ` winds equally around the three points and `(z²+c)/z²`
  has winding number `0` along `κ`.
* By `exists_holomorphic_log_of_loops` there is a holomorphic logarithm on `U_c`, which we
  normalise to be the principal logarithm near `∞`.
-/

open Complex Filter Topology Metric Set
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

/-- The region `{G_c > G_c(0)}` on which the Böttcher coordinate continues for `c ∉ M`. -/
def Uc (c : ℂ) : Set ℂ := {z | green_function c 0 < green_function c z}

lemma isOpen_Uc (c : ℂ) : IsOpen (Uc c) :=
  isOpen_lt continuous_const (continuous_green_function c)

lemma green_zero_pos {c : ℂ} (hc : c ∉ MandelbrotSet) : 0 < green_function c 0 :=
  (green_function_pos_iff_not_mem_K c 0).mpr hc

lemma isConnected_Uc {c : ℂ} (hc : c ∉ MandelbrotSet) : IsConnected (Uc c) :=
  isConnected_green_gt c (green_zero_pos hc)

lemma zero_notMem_Uc (c : ℂ) : (0 : ℂ) ∉ Uc c := fun h => lt_irrefl (green_function c 0) h

/-- A square root of `-c` is not in `U_c`: `G_c (±√-c) = G_c(0)/2`. -/
lemma sqrt_notMem_Uc {c a : ℂ} (ha : a ^ 2 = -c) : a ∉ Uc c := by
  intro h
  have h1 : green_function c (fc c a) = 2 * green_function c a :=
    green_function_functional_eq c a
  have h2 : fc c a = 0 := by rw [fc_eq, ha]; ring
  rw [h2] at h1
  have h3 := green_function_nonneg c a
  have : green_function c 0 < green_function c a := h
  linarith

lemma ne_zero_of_mem_Uc {c z : ℂ} (hz : z ∈ Uc c) : z ≠ 0 := fun h => zero_notMem_Uc c (h ▸ hz)

lemma one_add_div_sq_ne_zero_of_mem_Uc {c z : ℂ} (hz : z ∈ Uc c) : 1 + c / z ^ 2 ≠ 0 := by
  intro h
  have hz0 := ne_zero_of_mem_Uc hz
  have h2 : z ^ 2 = -c := by
    have : (1 + c / z ^ 2) * z ^ 2 = 0 := by rw [h]; ring
    rw [add_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hz0)] at this
    linear_combination this
  exact sqrt_notMem_Uc h2 hz

/-- The orbit of `0` is the orbit of the critical value shifted by one step. -/
lemma orbit_zero_succ (c : ℂ) (j : ℕ) : orbit c 0 (j + 1) = orbit c c j := by
  rw [← orbit_fc]; simp [fc]

/-- A square root `a` of `-c` has orbit `orbit c a (j+2) = orbit c c j`. -/
lemma orbit_sqrt_succ_succ {c a : ℂ} (ha : a ^ 2 = -c) (j : ℕ) :
    orbit c a (j + 2) = orbit c c j := by
  rw [← orbit_fc, show fc c a = 0 by rw [fc_eq, ha]; ring, orbit_zero_succ]

lemma exists_level_gt {c : ℂ} {Z : Set ℂ} (hZ : IsCompact Z) (hZU : Z ⊆ Uc c) :
    ∃ t' : ℝ, green_function c 0 < t' ∧ ∀ z ∈ Z, t' ≤ green_function c z := by
  by_cases hne : Z.Nonempty
  · obtain ⟨z₁, hz₁, hmin⟩ := hZ.exists_isMinOn hne (continuous_green_function c).continuousOn
    exact ⟨green_function c z₁, hZU hz₁, fun z hz => hmin hz⟩
  · exact ⟨green_function c 0 + 1, by linarith, fun z hz => absurd ⟨z, hz⟩ hne⟩

/-- **A connected set through `0, ±√-c` missing a given compact subset of `U_c`.** -/
theorem exists_connected_avoiding {c : ℂ} (hc : c ∉ MandelbrotSet) {Z : Set ℂ}
    (hZ : IsCompact Z) (hZU : Z ⊆ Uc c) :
    ∃ Y : Set ℂ, IsPreconnected Y ∧ (0 : ℂ) ∈ Y ∧ (∀ a : ℂ, a ^ 2 = -c → a ∈ Y) ∧
      ∀ y ∈ Y, y ∉ Z := by
  set t := green_function c 0 with ht
  have htpos : 0 < t := green_zero_pos hc
  obtain ⟨t', htt', hZt'⟩ := exists_level_gt hZ hZU
  obtain ⟨M₀, hM₀⟩ := exists_green_bound c
  set δ := t' - t with hδ
  have hδpos : 0 < δ := by linarith
  set R₀ := 48 * (1 + ‖c‖) with hR₀
  obtain ⟨N₀, hN₀⟩ := pow_unbounded_of_one_lt ((|M₀| + R₀ + 3 * ‖c‖ + 1) / δ)
    (by norm_num : (1 : ℝ) < 2)
  set N := N₀ + 2 with hN
  have h2N : |M₀| + R₀ + 3 * ‖c‖ + 1 < 2 ^ N * δ := by
    have h1 : (2 : ℝ) ^ N₀ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
    have h := (div_lt_iff₀ hδpos).mp hN₀
    nlinarith
  set r := max R₀ (Real.exp (2 ^ N * t) + 1) with hr
  have hCc : IsCompact (closedBall (0 : ℂ) r) := isCompact_closedBall _ _
  have hCp : IsPreconnected (closedBall (0 : ℂ) r) := (convex_closedBall _ _).isPreconnected
  have horb : ∀ j < N, orbit c c j ∈ closedBall (0 : ℂ) r := by
    intro j hj
    have hG : green_function c (orbit c c j) ≤ 2 ^ N * t := by
      rw [← orbit_zero_succ, green_function_iterate]
      have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    rw [mem_closedBall, dist_zero_right]
    exact norm_le_of_green_le c hG
  have hYp := isPreconnected_orbit_preimage c isClosed_closedBall hCp N horb
  refine ⟨(fun z => orbit c z N) ⁻¹' closedBall (0 : ℂ) r, hYp, ?_, ?_, ?_⟩
  · show orbit c 0 N ∈ closedBall (0 : ℂ) r
    have : N = (N - 1) + 1 := by omega
    rw [this, orbit_zero_succ]; exact horb _ (by omega)
  · intro a ha
    show orbit c a N ∈ closedBall (0 : ℂ) r
    have : N = (N - 2) + 2 := by omega
    rw [this, orbit_sqrt_succ_succ ha]; exact horb _ (by omega)
  · intro y hy hyZ
    have hGy : t' ≤ green_function c y := hZt' y hyZ
    have hGN : green_function c (orbit c y N) = 2 ^ N * green_function c y :=
      green_function_iterate c y N
    have h2N0 : (0 : ℝ) < 2 ^ N := by positivity
    have h2Nt' : (2 : ℝ) ^ N * t' ≤ 2 ^ N * green_function c y := by gcongr
    have hMlt : M₀ < green_function c (orbit c y N) := by
      rw [hGN]
      have : (2 : ℝ) ^ N * t' = 2 ^ N * t + 2 ^ N * δ := by rw [hδ]; ring
      nlinarith [le_abs_self M₀, abs_nonneg M₀, norm_nonneg c]
    have h1 := exp_green_sub_le_norm hM₀ hMlt
    have e1 : Real.exp (2 ^ N * t') ≤ Real.exp (green_function c (orbit c y N)) :=
      Real.exp_le_exp.mpr (by rw [hGN]; exact h2Nt')
    have e2 : Real.exp (2 ^ N * t') = Real.exp (2 ^ N * t) * Real.exp (2 ^ N * δ) := by
      rw [← Real.exp_add]; congr 1; rw [hδ]; ring
    have e3 : 1 + 2 ^ N * δ ≤ Real.exp (2 ^ N * δ) := by linarith [Real.add_one_le_exp (2 ^ N * δ)]
    have e4 : 1 ≤ Real.exp (2 ^ N * t) := Real.one_le_exp (by positivity)
    have e5 : Real.exp (2 ^ N * t) + 2 ^ N * δ ≤ Real.exp (2 ^ N * t') := by
      rw [e2]; nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ N * δ) (sub_nonneg.mpr e4)]
    have hn : r < ‖orbit c y N‖ := by
      rw [hr]
      refine max_lt ?_ ?_
      · linarith [abs_nonneg M₀]
      · linarith [abs_nonneg M₀, norm_nonneg c]
    have : ‖orbit c y N‖ ≤ r := by
      have := hy; rw [mem_preimage, mem_closedBall, dist_zero_right] at this; exact this
    linarith

/-- **Winding number of `1 + c/z²` along a loop of `U_c`.** -/
theorem windingNumber_one_add_div_sq_outside {c : ℂ} (hc : c ∉ MandelbrotSet) {κ q : C(𝕀, ℂ)}
    (hκ : ∀ s, κ s ∈ Uc c) (hl : κ 0 = κ 1) (hq : ∀ s, q s = 1 + c / κ s ^ 2) :
    MLC.Foundations.Wind.windingNumber q 0 = 0 := by
  open MLC.Foundations.Wind in
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a ^ 2 = -c := IsAlgClosed.exists_pow_nat_eq (-c) two_pos
  have hneg : (-a) ^ 2 = -c := by rw [neg_sq]; exact ha
  obtain ⟨Y, hYp, hY0, hYa, hYZ⟩ := exists_connected_avoiding hc (isCompact_range κ.continuous)
    (by rintro _ ⟨s, rfl⟩; exact hκ s)
  have hκ0 : ∀ s, κ s ≠ 0 := fun s h => zero_notMem_Uc c (h ▸ hκ s)
  have hκa : ∀ s, κ s - a ≠ 0 := fun s h =>
    sqrt_notMem_Uc ha (by rw [← sub_eq_zero.mp h]; exact hκ s)
  have hκb : ∀ s, κ s - -a ≠ 0 := fun s h =>
    sqrt_notMem_Uc hneg (by rw [← sub_eq_zero.mp h]; exact hκ s)
  have hq0 : ∀ s, q s ≠ 0 := fun s => by rw [hq]; exact one_add_div_sq_ne_zero_of_mem_Uc (hκ s)
  let κa : C(𝕀, ℂ) := subConst κ a
  let κb : C(𝕀, ℂ) := subConst κ (-a)
  let sq : C(𝕀, ℂ) := ⟨fun s => κ s * κ s, by fun_prop⟩
  let P : C(𝕀, ℂ) := ⟨fun s => (κ s - a) * (κ s - -a), by fun_prop⟩
  have hqloop : q 0 = q 1 := by rw [hq, hq, hl]
  have hPe : ∀ s, P s = q s * sq s := by
    intro s
    have := hκ0 s
    simp only [P, sq, ContinuousMap.coe_mk, hq]
    field_simp
    linear_combination -(ha)
  have e1 : windingNumber P 0 = windingNumber κa 0 + windingNumber κb 0 :=
    windingNumber_mul (fun s => rfl) hκa hκb (by simp [κa, hl]) (by simp [κb, hl])
  have e2 : windingNumber P 0 = windingNumber q 0 + windingNumber sq 0 :=
    windingNumber_mul hPe hq0 (fun s => mul_ne_zero (hκ0 s) (hκ0 s)) hqloop (by simp [sq, hl])
  have e3 : windingNumber sq 0 = windingNumber κ 0 + windingNumber κ 0 :=
    windingNumber_mul (fun s => rfl) hκ0 hκ0 hl hl
  have e4 : windingNumber κa 0 = windingNumber κ a :=
    windingNumber_congr (fun s => by simp [κa])
  have e5 : windingNumber κb 0 = windingNumber κ (-a) :=
    windingNumber_congr (fun s => by simp [κb])
  have e6 : windingNumber κ a = windingNumber κ 0 :=
    windingNumber_eq_of_isPreconnected κ hl hYp (fun z hz s h => hYZ z hz ⟨s, h⟩) (hYa a ha) hY0
  have e7 : windingNumber κ (-a) = windingNumber κ 0 :=
    windingNumber_eq_of_isPreconnected κ hl hYp (fun z hz s h => hYZ z hz ⟨s, h⟩)
      (hYa (-a) hneg) hY0
  omega

/-- The radius beyond which `z ∈ U_c` and `φ_c` is given by the series of `FDynBottcher`. -/
def farRadius (c : ℂ) : ℝ := max (48 * (1 + ‖c‖)) (Real.exp (green_function c 0) + 1)

lemma farRadius_nonneg (c : ℂ) : 0 ≤ farRadius c :=
  le_trans (by positivity) (le_max_left _ _)

lemma far_subset_Uc {c z : ℂ} (hz : farRadius c < ‖z‖) : z ∈ Uc c := by
  by_contra h
  exact absurd (norm_le_of_green_le c (not_lt.mp h)) (not_le.mpr hz)

lemma far_subset_dom {c z : ℂ} (hz : farRadius c < ‖z‖) : z ∈ bottcherDom c :=
  lt_of_le_of_lt (le_trans (R_le_big c) (le_max_left _ _)) hz

/-- **A holomorphic logarithm of `1 + c/z²` on `{G_c > G_c(0)}`** for `c ∉ M`, principal near
`∞`. -/
theorem exists_log_one_add_div_sq_outside {c : ℂ} (hc : c ∉ MandelbrotSet) :
    ∃ ℓ : ℂ → ℂ, DifferentiableOn ℂ ℓ (Uc c) ∧ (∀ z ∈ Uc c, exp (ℓ z) = 1 + c / z ^ 2) ∧
      ∀ z : ℂ, farRadius c < ‖z‖ → ℓ z = Complex.log (1 + c / z ^ 2) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => 1 + c / z ^ 2) (Uc c) := fun z hz =>
    (differentiableAt_one_add_div_sq (ne_zero_of_mem_Uc hz)).differentiableWithinAt
  obtain ⟨L, hLd, hL⟩ := MLC.Foundations.Wind.exists_holomorphic_log_of_loops (isOpen_Uc c)
    (isConnected_Uc hc) hdiff (fun z hz => one_add_div_sq_ne_zero_of_mem_Uc hz)
    (fun κ q hκ hl hq => windingNumber_one_add_div_sq_outside hc hκ hl hq)
  set X : Set ℂ := {z : ℂ | farRadius c < ‖z‖} with hX
  have hXU : X ⊆ Uc c := fun z hz => far_subset_Uc hz
  have hXd : ∀ z ∈ X, z ∈ bottcherDom c := fun z hz => far_subset_dom hz
  have : PreconnectedSpace X :=
    isPreconnected_iff_preconnectedSpace.mp (isConnected_norm_gt (farRadius_nonneg c)).isPreconnected
  have hslit : ∀ z ∈ X, 1 + c / z ^ 2 ∈ slitPlane := fun z hz =>
    one_add_div_sq_mem_slitPlane (hXd z hz)
  have hlogc : ContinuousOn (fun z : ℂ => Complex.log (1 + c / z ^ 2)) X :=
    fun z hz => ((differentiableAt_one_add_div_sq (ne_zero_of_mem_dom (hXd z hz))).clog
      (hslit z hz)).continuousAt.continuousWithinAt
  obtain ⟨n, hn⟩ := MLC.Foundations.Wind.continuous_log_unique
    (X := X) (L₁ := fun z => L z) (L₂ := fun z => Complex.log (1 + c / (z : ℂ) ^ 2))
    ((hLd.continuousOn.mono hXU).domRestrict) hlogc.domRestrict
    (fun z => by
      rw [hL z (hXU z.2), Complex.exp_log (one_add_div_sq_ne_zero (hXd z z.2))])
  refine ⟨fun z => L z - n * (2 * π * I), hLd.sub_const _, fun z hz => ?_, fun z hz => ?_⟩
  · rw [Complex.exp_sub, hL z hz, Complex.exp_int_mul_two_pi_mul_I, div_one]
  · have := hn ⟨z, hz⟩
    show L z - n * (2 * π * I) = _
    rw [this]; ring

end

end MLC.Quadratic
