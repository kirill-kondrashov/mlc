import Mlc.Foundations.FHypMetric
/-!
# The hyperbolic metric of a domain conformally equivalent to the disc

A **disc chart** of an open set `Ω ⊆ ℂ` (`DiscChart Ω`) is a holomorphic bijection `φ` of `Ω` onto
the unit disc `𝔻` with holomorphic inverse. By the Riemann mapping theorem every simply connected
domain `Ω ≠ ℂ` has one; that theorem is absent from Mathlib, and every statement below takes the
chart as data. The hyperbolic distance and density of `Ω` are (Ahlfors, *Conformal invariants*,
§1-5; Beardon–Minda, §7; Carleson–Gamelin, I.4)

* `DiscChart.dist φ z w = d_𝔻(φ z, φ w)` and `DiscChart.density φ z = λ_𝔻(φ z) |φ'(z)|`.

Main results:

* `DiscChart.dist_eq_dist`, `DiscChart.density_eq_density`: **independence of the chart** (two
  charts differ by a disc automorphism, `DiscChart.isDiscAut_trans`);
* `DiscChart.dist_triangle`, `dist_comm`, `dist_eq_zero_iff`: `d_Ω` is a metric on `Ω`;
* `DiscChart.dist_map_le`, `DiscChart.density_map_le`: **Schwarz–Pick for holomorphic maps**
  `F : Ω → Ω'` between such domains; the special case `F = id`:
  **`DiscChart.dist_mono`, `DiscChart.density_mono`** (monotonicity under inclusion
  `Ω ⊆ Ω'`: `d_{Ω'} ≤ d_Ω` and `ρ_{Ω'} ≤ ρ_Ω` on `Ω`);
* `DiscChart.dist_map_eq`: conformal invariance under biholomorphisms;
* the standard examples (non-vacuity): `DiscChart.unitDisc` (`d = hypDist`),
  `DiscChart.ball c r` (`ρ(z) = 2r / (r² - |z - c|²)`), and `DiscChart.upperHalfPlane`, whose
  distance is **Mathlib's hyperbolic distance on `ℍ`** (`DiscChart.upperHalfPlane_dist`) and whose
  density is `1 / Im z` (`DiscChart.upperHalfPlane_density`).
-/

namespace MLC.Foundations.Hyp

open Complex Metric Set Real Filter Topology
open scoped UpperHalfPlane

noncomputable section

/-- A **disc chart** of the open set `Ω`: a holomorphic bijection `Ω → 𝔻` with holomorphic
inverse `𝔻 → Ω` (a Riemann map of `Ω`). -/
structure DiscChart (Ω : Set ℂ) where
  /-- The map `Ω → 𝔻`. -/
  toFun : ℂ → ℂ
  /-- The inverse map `𝔻 → Ω`. -/
  invFun : ℂ → ℂ
  isOpen : IsOpen Ω
  differentiableOn : DifferentiableOn ℂ toFun Ω
  differentiableOn_inv : DifferentiableOn ℂ invFun (ball 0 1)
  mapsTo : MapsTo toFun Ω (ball 0 1)
  mapsTo_inv : MapsTo invFun (ball 0 1) Ω
  left_inv : LeftInvOn invFun toFun Ω
  right_inv : RightInvOn invFun toFun (ball 0 1)

namespace DiscChart

variable {Ω Ω' : Set ℂ}

instance : CoeFun (DiscChart Ω) (fun _ => ℂ → ℂ) := ⟨DiscChart.toFun⟩

variable (φ : DiscChart Ω)

theorem norm_lt_one {z : ℂ} (hz : z ∈ Ω) : ‖φ z‖ < 1 := mem_ball_zero_iff.1 (φ.mapsTo hz)

theorem bijOn : BijOn φ Ω (ball 0 1) := InvOn.bijOn ⟨φ.left_inv, φ.right_inv⟩ φ.mapsTo φ.mapsTo_inv

theorem differentiableAt {z : ℂ} (hz : z ∈ Ω) : DifferentiableAt ℂ φ z :=
  φ.differentiableOn.differentiableAt (φ.isOpen.mem_nhds hz)

theorem differentiableAt_inv {u : ℂ} (hu : ‖u‖ < 1) : DifferentiableAt ℂ φ.invFun u :=
  φ.differentiableOn_inv.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hu))

/-- The derivative of a chart does not vanish. -/
theorem deriv_ne_zero {z : ℂ} (hz : z ∈ Ω) : deriv φ z ≠ 0 := by
  have hev : φ.invFun ∘ φ =ᶠ[𝓝 z] id :=
    eventually_of_mem (φ.isOpen.mem_nhds hz) fun x hx => φ.left_inv hx
  have h1 := hev.deriv_eq
  rw [deriv_comp z (φ.differentiableAt_inv (φ.norm_lt_one hz)) (φ.differentiableAt hz),
    deriv_id] at h1
  exact right_ne_zero_of_mul (h1 ▸ one_ne_zero)

/-- The **hyperbolic distance** of `Ω` computed in the chart `φ`. -/
def dist (z w : ℂ) : ℝ := hypDist (φ z) (φ w)

/-- The **hyperbolic density** of `Ω` computed in the chart `φ`: `λ_𝔻(φ z) |φ'(z)|`. -/
def density (z : ℂ) : ℝ := hypDensity (φ z) * ‖deriv φ z‖

theorem density_pos {z : ℂ} (hz : z ∈ Ω) : 0 < φ.density z :=
  mul_pos (hypDensity_pos (φ.norm_lt_one hz)) (norm_pos_iff.2 (φ.deriv_ne_zero hz))

theorem dist_nonneg (z w : ℂ) : 0 ≤ φ.dist z w := hypDist_nonneg _ _

theorem dist_comm (z w : ℂ) : φ.dist z w = φ.dist w z := hypDist_comm _ _

@[simp] theorem dist_self (z : ℂ) : φ.dist z z = 0 := hypDist_self _

theorem dist_eq_zero_iff {z w : ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) : φ.dist z w = 0 ↔ z = w := by
  rw [dist, hypDist_eq_zero_iff (φ.norm_lt_one hz) (φ.norm_lt_one hw)]
  exact ⟨fun h => φ.bijOn.injOn hz hw h, fun h => h ▸ rfl⟩

theorem dist_triangle {z u w : ℂ} (hz : z ∈ Ω) (hu : u ∈ Ω) (hw : w ∈ Ω) :
    φ.dist z w ≤ φ.dist z u + φ.dist u w :=
  hypDist_triangle (φ.norm_lt_one hz) (φ.norm_lt_one hu) (φ.norm_lt_one hw)

/-! ### Schwarz–Pick for holomorphic maps between domains -/

variable (ψ : DiscChart Ω')

/-- The self-map `ψ ∘ F ∘ φ⁻¹` of the disc induced by a holomorphic `F : Ω → Ω'`. -/
theorem mapsTo_conj {F : ℂ → ℂ} (hF : MapsTo F Ω Ω') :
    MapsTo (ψ ∘ F ∘ φ.invFun) (ball 0 1) (ball 0 1) :=
  ψ.mapsTo.comp (hF.comp φ.mapsTo_inv)

theorem differentiableOn_conj {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F Ω) (hF : MapsTo F Ω Ω') :
    DifferentiableOn ℂ (ψ ∘ F ∘ φ.invFun) (ball 0 1) :=
  ψ.differentiableOn.comp (hFd.comp φ.differentiableOn_inv φ.mapsTo_inv) (hF.comp φ.mapsTo_inv)

/-- **Schwarz–Pick for domains**: a holomorphic map `F : Ω → Ω'` does not increase the hyperbolic
distance, `d_{Ω'}(F z, F w) ≤ d_Ω(z, w)`. -/
theorem dist_map_le {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F Ω) (hF : MapsTo F Ω Ω') {z w : ℂ}
    (hz : z ∈ Ω) (hw : w ∈ Ω) : ψ.dist (F z) (F w) ≤ φ.dist z w := by
  have h := hypDist_le_of_mapsTo (φ.differentiableOn_conj ψ hFd hF) (φ.mapsTo_conj ψ hF)
    (φ.norm_lt_one hz) (φ.norm_lt_one hw)
  simp only [Function.comp, φ.left_inv hz, φ.left_inv hw] at h
  exact h

/-- **Schwarz–Pick for domains, infinitesimal form**: `ρ_{Ω'}(F z) |F'(z)| ≤ ρ_Ω(z)`. -/
theorem density_map_le {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F Ω) (hF : MapsTo F Ω Ω') {z : ℂ}
    (hz : z ∈ Ω) : ψ.density (F z) * ‖deriv F z‖ ≤ φ.density z := by
  set G := ψ ∘ F ∘ φ.invFun with hG
  have hGd := φ.differentiableOn_conj ψ hFd hF
  have hφz := φ.norm_lt_one hz
  have h := hypDensity_mul_norm_deriv_le hGd (φ.mapsTo_conj ψ hF) hφz
  -- `ψ ∘ F = G ∘ φ` near `z`
  have hev : ψ ∘ F =ᶠ[𝓝 z] G ∘ φ :=
    eventually_of_mem (φ.isOpen.mem_nhds hz) fun x hx => by
      simp only [hG, Function.comp, φ.left_inv hx]
  have hFz : DifferentiableAt ℂ F z := hFd.differentiableAt (φ.isOpen.mem_nhds hz)
  have hGφ : DifferentiableAt ℂ G (φ z) :=
    hGd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hφz))
  have hd := hev.deriv_eq
  rw [deriv_comp z (ψ.differentiableAt (hF hz)) hFz, deriv_comp z hGφ (φ.differentiableAt hz)] at hd
  have hGv : G (φ z) = ψ (F z) := by simp only [hG, Function.comp, φ.left_inv hz]
  change hypDensity (G (φ z)) * ‖deriv G (φ z)‖ ≤ _ at h
  rw [hGv] at h
  unfold density
  calc hypDensity (ψ (F z)) * ‖deriv ψ.toFun (F z)‖ * ‖deriv F z‖
      = hypDensity (ψ (F z)) * ‖deriv G (φ z)‖ * ‖deriv φ z‖ := by
        rw [mul_assoc, ← norm_mul, hd, norm_mul, mul_assoc]
    _ ≤ hypDensity (φ z) * ‖deriv φ z‖ := by gcongr

/-- **Monotonicity of the hyperbolic distance**: if `Ω ⊆ Ω'` then `d_{Ω'} ≤ d_Ω` on `Ω`. -/
theorem dist_mono (hΩ : Ω ⊆ Ω') {z w : ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    ψ.dist z w ≤ φ.dist z w :=
  φ.dist_map_le ψ differentiableOn_id (fun _ hx => hΩ hx) hz hw

/-- **Monotonicity of the hyperbolic density**: if `Ω ⊆ Ω'` then `ρ_{Ω'} ≤ ρ_Ω` on `Ω`. -/
theorem density_mono (hΩ : Ω ⊆ Ω') {z : ℂ} (hz : z ∈ Ω) : ψ.density z ≤ φ.density z := by
  simpa using φ.density_map_le ψ differentiableOn_id (fun _ hx => hΩ hx) hz

/-! ### Independence of the chart -/

/-- Two charts of the same domain differ by an automorphism of the disc. -/
theorem isDiscAut_trans (ψ : DiscChart Ω) : IsDiscAut (ψ ∘ φ.invFun) :=
  ⟨φ.differentiableOn_conj ψ differentiableOn_id (mapsTo_id Ω) |>.mono subset_rfl,
    φ.mapsTo_conj ψ (mapsTo_id Ω), φ ∘ ψ.invFun,
    ψ.differentiableOn_conj φ differentiableOn_id (mapsTo_id Ω),
    ψ.mapsTo_conj φ (mapsTo_id Ω),
    fun u hu => by simp [Function.comp, ψ.left_inv (φ.mapsTo_inv hu), φ.right_inv hu],
    fun u hu => by simp [Function.comp, φ.left_inv (ψ.mapsTo_inv hu), ψ.right_inv hu]⟩

/-- **The hyperbolic distance does not depend on the chart.** -/
theorem dist_eq_dist (ψ : DiscChart Ω) {z w : ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    ψ.dist z w = φ.dist z w :=
  le_antisymm (φ.dist_mono ψ subset_rfl hz hw) (ψ.dist_mono φ subset_rfl hz hw)

/-- **The hyperbolic density does not depend on the chart.** -/
theorem density_eq_density (ψ : DiscChart Ω) {z : ℂ} (hz : z ∈ Ω) :
    ψ.density z = φ.density z :=
  le_antisymm (φ.density_mono ψ subset_rfl hz) (ψ.density_mono φ subset_rfl hz)

/-- **Conformal invariance**: if `F` maps `Ω` biholomorphically onto `Ω'` (with holomorphic
inverse `G`), then `d_{Ω'}(F z, F w) = d_Ω(z, w)`. -/
theorem dist_map_eq {F G : ℂ → ℂ} (hFd : DifferentiableOn ℂ F Ω) (hF : MapsTo F Ω Ω')
    (hGd : DifferentiableOn ℂ G Ω') (hG : MapsTo G Ω' Ω) (hGF : LeftInvOn G F Ω) {z w : ℂ}
    (hz : z ∈ Ω) (hw : w ∈ Ω) : ψ.dist (F z) (F w) = φ.dist z w := by
  refine le_antisymm (φ.dist_map_le ψ hFd hF hz hw) ?_
  have := ψ.dist_map_le φ hGd hG (hF hz) (hF hw)
  rwa [hGF hz, hGF hw] at this

/-! ### Examples -/

/-- The identity chart of the unit disc. -/
def unitDisc : DiscChart (ball (0 : ℂ) 1) where
  toFun := id
  invFun := id
  isOpen := isOpen_ball
  differentiableOn := differentiableOn_id
  differentiableOn_inv := differentiableOn_id
  mapsTo := mapsTo_id _
  mapsTo_inv := mapsTo_id _
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl

@[simp] theorem unitDisc_dist (z w : ℂ) : unitDisc.dist z w = hypDist z w := rfl

@[simp] theorem unitDisc_density (z : ℂ) : unitDisc.density z = hypDensity z := by
  simp [density, unitDisc]

/-- The affine chart `z ↦ (z - c) / r` of the disc `B(c, r)`. -/
def ball (c : ℂ) {r : ℝ} (hr : 0 < r) : DiscChart (Metric.ball c r) where
  toFun z := (z - c) / r
  invFun u := c + r * u
  isOpen := isOpen_ball
  differentiableOn := ((differentiable_id.sub_const c).div_const _).differentiableOn
  differentiableOn_inv := ((differentiable_id.const_mul _).const_add c).differentiableOn
  mapsTo z hz := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      div_lt_one hr, ← dist_eq_norm]
    exact hz
  mapsTo_inv u hu := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    have := mem_ball_zero_iff.1 hu
    nlinarith
  left_inv z _ := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only
    field_simp
    ring
  right_inv u _ := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only
    field_simp
    ring

theorem ball_apply (c : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) : ball c hr z = (z - c) / r := rfl

/-- The hyperbolic density of the disc `B(c, r)`: `2 r / (r² - |z - c|²)`. -/
theorem ball_density (c : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ Metric.ball c r) :
    (ball c hr).density z = 2 * r / (r ^ 2 - ‖z - c‖ ^ 2) := by
  have hd : deriv (ball c hr).toFun z = 1 / r := by
    have : HasDerivAt (fun z : ℂ => (z - c) / r) (1 / r) z :=
      ((hasDerivAt_id z).sub_const c).div_const _
    exact this.deriv
  have hzc : ‖z - c‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have h1 : 0 < r ^ 2 - ‖z - c‖ ^ 2 := by nlinarith [norm_nonneg (z - c)]
  unfold density hypDensity
  rw [hd, ball_apply, norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    norm_one]
  field_simp

/-- The hyperbolic distance of the disc `B(c, r)`. -/
theorem ball_dist (c : ℂ) {r : ℝ} (hr : 0 < r) (z w : ℂ) :
    (ball c hr).dist z w = hypDist ((z - c) / r) ((w - c) / r) := rfl

/-- The distance from the center in `B(c, r)`: `log ((r + |z - c|) / (r - |z - c|))`. -/
theorem ball_dist_center (c : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ Metric.ball c r) :
    (ball c hr).dist c z = Real.log ((1 + ‖z - c‖ / r) / (1 - ‖z - c‖ / r)) := by
  have hzc : ‖z - c‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have hn : ‖(z - c) / r‖ = ‖z - c‖ / r := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  rw [ball_dist, sub_self, zero_div, hypDist_zero_left (by rw [hn, div_lt_one hr]; exact hzc), hn]

/-- The Cayley chart of the upper half plane `{Im z > 0}`. -/
def upperHalfPlane : DiscChart {z : ℂ | 0 < z.im} where
  toFun := cayley
  invFun := cayleyInv
  isOpen := isOpen_lt continuous_const Complex.continuous_im
  differentiableOn := by
    intro z hz
    have hn : DifferentiableAt ℂ (fun w : ℂ => w - I) z := differentiableAt_id.sub_const I
    have hd : DifferentiableAt ℂ (fun w : ℂ => w + I) z := differentiableAt_id.add_const I
    have := hn.div hd (add_I_ne_zero hz)
    exact this.differentiableWithinAt
  differentiableOn_inv := by
    intro z hz
    have hn : DifferentiableAt ℂ (fun u : ℂ => I * (1 + u)) z :=
      (differentiableAt_const I).mul ((differentiableAt_const (1 : ℂ)).add differentiableAt_id)
    have hd : DifferentiableAt ℂ (fun u : ℂ => 1 - u) z :=
      (differentiableAt_const (1 : ℂ)).sub differentiableAt_id
    have := hn.div hd (one_sub_ne_zero_of_norm_lt_one (mem_ball_zero_iff.1 hz))
    exact this.differentiableWithinAt
  mapsTo _ hz := cayley_mem_ball hz
  mapsTo_inv _ hz := cayleyInv_im_pos (mem_ball_zero_iff.1 hz)
  left_inv _ hz := cayleyInv_cayley hz
  right_inv _ hz := cayley_cayleyInv (mem_ball_zero_iff.1 hz)

/-- **The hyperbolic distance of the upper half plane is Mathlib's metric on `ℍ`.** -/
theorem upperHalfPlane_dist (z w : ℍ) : upperHalfPlane.dist z w = Dist.dist z w :=
  hypDist_cayley z w

/-- **The hyperbolic density of the upper half plane is `1 / Im z`.** -/
theorem upperHalfPlane_density {z : ℂ} (hz : 0 < z.im) :
    upperHalfPlane.density z = 1 / z.im := by
  have hne := add_I_ne_zero hz
  have hd : HasDerivAt cayley (2 * I / (z + I) ^ 2) z := by
    have := ((hasDerivAt_id z).sub_const I).div ((hasDerivAt_id z).add_const I) hne
    convert this using 1
    · funext w; rfl
    · simp only [id]; ring
  have hN : 0 < ‖z + I‖ := norm_pos_iff.2 hne
  have key : ‖z + I‖ ^ 2 - ‖z - I‖ ^ 2 = 4 * z.im := by
    rw [Complex.sq_norm, Complex.sq_norm]; exact normSq_add_I_sub_normSq_sub_I z
  have h1 : ‖cayley z‖ ^ 2 = ‖z - I‖ ^ 2 / ‖z + I‖ ^ 2 := by
    rw [cayley, norm_div, div_pow]
  unfold density hypDensity
  change 2 / (1 - ‖cayley z‖ ^ 2) * ‖deriv cayley z‖ = 1 / z.im
  rw [hd.deriv, h1, norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have h3 : 1 - ‖z - I‖ ^ 2 / ‖z + I‖ ^ 2 = 4 * z.im / ‖z + I‖ ^ 2 := by
    field_simp; linarith
  rw [h3]
  field_simp
  ring

end DiscChart

open scoped Classical in
/-- The hyperbolic distance of a domain `Ω` that admits a disc chart, computed in a chosen chart
(`hypDistOn_eq` shows that every chart gives the same value; the value `0` when `Ω` has no disc
chart is a convention that no theorem below uses). -/
def hypDistOn (Ω : Set ℂ) (z w : ℂ) : ℝ :=
  if h : Nonempty (DiscChart Ω) then h.some.dist z w else 0

theorem hypDistOn_eq {Ω : Set ℂ} (φ : DiscChart Ω) {z w : ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    hypDistOn Ω z w = φ.dist z w := by
  have h : Nonempty (DiscChart Ω) := ⟨φ⟩
  rw [hypDistOn, dite_eq_left h]
  exact φ.dist_eq_dist h.some hz hw

open scoped Classical in
/-- The hyperbolic density of a domain `Ω` that admits a disc chart (see `hypDistOn`). -/
def hypDensityOn (Ω : Set ℂ) (z : ℂ) : ℝ :=
  if h : Nonempty (DiscChart Ω) then h.some.density z else 0

theorem hypDensityOn_eq {Ω : Set ℂ} (φ : DiscChart Ω) {z : ℂ} (hz : z ∈ Ω) :
    hypDensityOn Ω z = φ.density z := by
  have h : Nonempty (DiscChart Ω) := ⟨φ⟩
  rw [hypDensityOn, dite_eq_left h]
  exact φ.density_eq_density h.some hz

end

end MLC.Foundations.Hyp
