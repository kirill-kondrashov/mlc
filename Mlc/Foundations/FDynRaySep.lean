import Mlc.Foundations.FDynRays
import Mlc.Foundations.FExtCoord
import Mlc.Foundations.FWindJordan
import Mlc.Foundations.FWindProps

/-!
# Two external rays landing at one point separate the exterior sectors

Let `ψ` be an inverse Böttcher coordinate of `z² + c` (`IsInvBottcher`) and let the rays of angles
`θ₁ < θ₂ < θ₁ + 1` land at the same point `z`. The *sector* `A` is the set of points
`ψ (exp (2πiφ + s))`, `θ₁ < φ < θ₂`, `s > 0`, and `B` the one with `θ₂ < φ < θ₁ + 1`. We prove:

**`rays_separate`**: no path from a point of `A` to a point of `B` avoids the two rays and `z`.

This is the first topological statement about the dynamical plane: it makes the puzzle partition
by rays meaningful. There is no Jordan curve theorem in the proof; it uses winding numbers only.

Proof. For a potential `ρ` larger than every potential seen on the path, let
`C₁ = ray₁ · arc_A · ray₂⁻¹` and `C₂ = ray₂ · arc_B · ray₁⁻¹` be the loops through `z` closed up by
the arcs of the equipotential `G = ρ` through `A` and through `B`. The rays cancel in
`ind C₁ + ind C₂`, so `ind C₁ + ind C₂ = ind (equipotential)`, which is `1` at a point of the
exterior with potential `< ρ` (the loop `ψ ∘ circle` against the identity circle, by the leash
lemma). A point of `A` is joined to `∞` by its radial ray, which avoids `C₂`, so `ind C₂ = 0` there
and `ind C₁ = 1`; a point of `B` is joined to `∞` off `C₁`, so `ind C₁ = 0` there. The winding
number is constant along the path, which gives `1 = 0`.
-/

open Complex Filter Topology Metric Set
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

open MLC.Foundations.Wind

variable {G : ℂ → ℝ} {ψ : ℂ → ℂ}

/-! ## Angles and potentials -/

lemma exp_ray_eq_iff {α β s t : ℝ} :
    Complex.exp ((α : ℂ) * I + (s : ℂ)) = Complex.exp ((β : ℂ) * I + (t : ℂ)) ↔
      s = t ∧ ∃ k : ℤ, α = β + 2 * π * k := by
  constructor
  · intro h
    have hn := congrArg norm h
    rw [norm_exp_ray, norm_exp_ray] at hn
    have hst : s = t := Real.exp_injective hn
    refine ⟨hst, ?_⟩
    obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn'
    simp at this
    linarith
  · rintro ⟨rfl, k, hk⟩
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by rw [hk]; push_cast; ring⟩

lemma extRay_add_one (ψ : ℂ → ℂ) (θ s : ℝ) : extRay ψ (θ + 1) s = extRay ψ θ s := by
  unfold extRay
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨1, by push_cast; ring⟩

/-- Two points of the exterior rays coincide iff the potentials agree and the angles agree mod `1`. -/
lemma IsExtCoord.extRay_eq_iff (h : IsExtCoord G ψ) {θ θ' s s' : ℝ} (hs : 0 < s)
    (hs' : 0 < s') :
    extRay ψ θ s = extRay ψ θ' s' ↔ s = s' ∧ ∃ k : ℤ, θ = θ' + k := by
  constructor
  · intro heq
    have h1 := h.inj (one_lt_norm_exp_ray hs) (one_lt_norm_exp_ray hs') heq
    obtain ⟨hss, k, hk⟩ := exp_ray_eq_iff.1 h1
    refine ⟨hss, k, ?_⟩
    have : 2 * π * θ = 2 * π * θ' + 2 * π * k := hk
    have hpi : (2 * π) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpi
    linarith
  · rintro ⟨rfl, k, hk⟩
    unfold extRay
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by rw [hk]; push_cast; ring⟩

lemma IsExtCoord.extRay_ne_of_angle (h : IsExtCoord G ψ) {θ φ s s' : ℝ} (hs : 0 < s)
    (hs' : 0 < s') (hang : ∀ k : ℤ, θ ≠ φ + k) : extRay ψ θ s ≠ extRay ψ φ s' := fun heq =>
  let ⟨_, k, hk⟩ := (h.extRay_eq_iff hs hs').1 heq
  hang k hk

lemma IsExtCoord.extRay_ne_of_potential (h : IsExtCoord G ψ) {θ φ s s' : ℝ} (hs : 0 < s)
    (hs' : 0 < s') (hss : s ≠ s') : extRay ψ θ s ≠ extRay ψ φ s' := fun heq =>
  hss ((h.extRay_eq_iff hs hs').1 heq).1

/-! ## Continuity of the rays in both variables -/

lemma IsExtCoord.continuousOn_extRay2 (h : IsExtCoord G ψ) :
    ContinuousOn (fun p : ℝ × ℝ => extRay ψ p.1 p.2) {p | 0 < p.2} :=
  h.diff.continuousOn.comp
    (by fun_prop : Continuous fun p : ℝ × ℝ =>
      Complex.exp (((2 * π * p.1 : ℝ) : ℂ) * I + (p.2 : ℂ))).continuousOn
    (fun p hp => one_lt_norm_exp_ray hp)

lemma IsExtCoord.continuous_extRay_angle (h : IsExtCoord G ψ) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (fun x : ℝ => extRay ψ x ρ) := by
  have := h.continuousOn_extRay2.comp_continuous (f := fun x : ℝ => (x, ρ)) (by fun_prop)
    (fun x => hρ)
  exact this

/-! ## The ray as a path from its landing point -/

/-- The ray of angle `θ`, extended by the landing point at potential `0`. -/
def rayG (ψ : ℂ → ℂ) (z : ℂ) (θ : ℝ) (s : ℝ) : ℂ := if s = 0 then z else extRay ψ θ s

lemma rayG_zero (ψ : ℂ → ℂ) (z : ℂ) (θ : ℝ) : rayG ψ z θ 0 = z := by simp [rayG]

lemma rayG_of_ne (ψ : ℂ → ℂ) (z : ℂ) (θ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    rayG ψ z θ s = extRay ψ θ s := by simp [rayG, hs]

lemma IsExtCoord.continuousOn_rayG (h : IsExtCoord G ψ) {z : ℂ} {θ : ℝ}
    (hz : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 z)) : ContinuousOn (rayG ψ z θ) (Ici 0) := by
  intro s hs
  rcases (mem_Ici.1 hs).eq_or_lt with rfl | hpos
  · rw [← continuousWithinAt_Ioi_iff_Ici]
    unfold ContinuousWithinAt
    rw [rayG_zero]
    refine hz.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (rayG_of_ne ψ z θ (ne_of_gt hs)).symm
  · have hcont : ContinuousAt (extRay ψ θ) s :=
      (h.extRay_continuousOn θ).continuousAt (Ioi_mem_nhds hpos)
    refine (hcont.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds hpos] with x hx
    exact (rayG_of_ne ψ z θ (ne_of_gt hx)).symm

/-- The ray of angle `θ` from its landing point `z` up to potential `ρ`. -/
def rayPath (h : IsExtCoord G ψ) {z : ℂ} {θ ρ : ℝ} (hρ : 0 < ρ)
    (hz : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 z)) : Path z (extRay ψ θ ρ) where
  toFun t := rayG ψ z θ (ρ * (t : ℝ))
  continuous_toFun :=
    (h.continuousOn_rayG hz).comp_continuous (by fun_prop)
      (fun t => mul_nonneg hρ.le t.2.1)
  source' := by simp [rayG_zero]
  target' := by simp [rayG_of_ne ψ z θ hρ.ne']

lemma rayPath_apply (h : IsExtCoord G ψ) {z : ℂ} {θ ρ : ℝ} (hρ : 0 < ρ)
    (hz : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 z)) (t : 𝕀) :
    rayPath h hρ hz t = rayG ψ z θ (ρ * (t : ℝ)) := rfl

/-- Every point of the ray path is the landing point or a point of the ray below potential `ρ`. -/
lemma rayPath_cases (h : IsExtCoord G ψ) {z : ℂ} {θ ρ : ℝ} (hρ : 0 < ρ)
    (hz : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 z)) (t : 𝕀) :
    rayPath h hρ hz t = z ∨ ∃ s : ℝ, 0 < s ∧ rayPath h hρ hz t = extRay ψ θ s := by
  rw [rayPath_apply]
  by_cases h0 : ρ * (t : ℝ) = 0
  · left; rw [h0, rayG_zero]
  · right
    refine ⟨ρ * t, lt_of_le_of_ne (mul_nonneg hρ.le t.2.1) (Ne.symm h0), rayG_of_ne ψ z θ h0⟩

/-- The arc of the equipotential `G = ρ` from angle `α` to angle `β`. -/
def arcPath (h : IsExtCoord G ψ) {ρ : ℝ} (hρ : 0 < ρ) (α β : ℝ) :
    Path (extRay ψ α ρ) (extRay ψ β ρ) where
  toFun t := extRay ψ (α + (t : ℝ) * (β - α)) ρ
  continuous_toFun := (h.continuous_extRay_angle hρ).comp (by fun_prop)
  source' := by simp
  target' := by simp

lemma arcPath_apply (h : IsExtCoord G ψ) {ρ : ℝ} (hρ : 0 < ρ) (α β : ℝ) (t : 𝕀) :
    arcPath h hρ α β t = extRay ψ (α + (t : ℝ) * (β - α)) ρ := rfl

/-! ## The equipotential circle winds once around a point of lower potential -/

/-- The full equipotential `G = ρ`, starting at angle `α`, as a loop. -/
def circ (h : IsExtCoord G ψ) {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ) : C(𝕀, ℂ) :=
  ⟨fun t => extRay ψ (α + (t : ℝ)) ρ, (h.continuous_extRay_angle hρ).comp (by fun_prop)⟩

lemma circ_apply (h : IsExtCoord G ψ) {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ) (t : 𝕀) :
    circ h hρ α t = extRay ψ (α + (t : ℝ)) ρ := rfl

lemma circ_loop (h : IsExtCoord G ψ) {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ) :
    circ h hρ α 0 = circ h hρ α 1 := by
  simp only [circ_apply, Set.Icc.coe_zero, Set.Icc.coe_one, add_zero, extRay_add_one]

/-- **The equipotential winds once.** For `q` of Green function below `ρ`, the loop
`t ↦ ψ (exp (ρ + 2πi (α + t)))` has winding number `1` around `q`. -/
theorem IsExtCoord.windingNumber_circ (h : IsExtCoord G ψ) {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ)
    {q : ℂ} (hq : G q < ρ) : windingNumber (circ h hρ α) q = 1 := by
  obtain ⟨R', hR'⟩ := h.asymp (1 / 4) (by norm_num)
  obtain ⟨T, hTρ, hTR, hTq⟩ : ∃ T : ℝ, ρ ≤ T ∧ R' < Real.exp T ∧ 2 * ‖q‖ < Real.exp T := by
    refine ⟨max ρ (Real.log (max R' (2 * ‖q‖) + 1)), le_max_left _ _, ?_, ?_⟩ <;>
    · have hM : 0 < max R' (2 * ‖q‖) + 1 := by
        have : 0 ≤ 2 * ‖q‖ := by positivity
        have := le_max_right R' (2 * ‖q‖); linarith
      have h1 : max R' (2 * ‖q‖) + 1 ≤ Real.exp (max ρ (Real.log (max R' (2 * ‖q‖) + 1))) := by
        calc max R' (2 * ‖q‖) + 1 = Real.exp (Real.log (max R' (2 * ‖q‖) + 1)) :=
              (Real.exp_log hM).symm
          _ ≤ _ := Real.exp_le_exp.2 (le_max_right _ _)
      first
        | linarith [le_max_left R' (2 * ‖q‖)]
        | linarith [le_max_right R' (2 * ‖q‖)]
  have hTpos : 0 < T := lt_of_lt_of_le hρ hTρ
  -- the homotopy from radius `ρ` to radius `T`
  have hcontH : Continuous fun x : 𝕀 × 𝕀 =>
      extRay ψ (α + (x.1 : ℝ)) (ρ + (x.2 : ℝ) * (T - ρ)) :=
    h.continuousOn_extRay2.comp_continuous
      (f := fun x : 𝕀 × 𝕀 => ((α + (x.1 : ℝ), ρ + (x.2 : ℝ) * (T - ρ)) : ℝ × ℝ))
      (by fun_prop) (fun x => by
        have : 0 ≤ (x.2 : ℝ) * (T - ρ) := mul_nonneg x.2.2.1 (by linarith)
        show 0 < ρ + (x.2 : ℝ) * (T - ρ)
        linarith)
  let H : C(𝕀 × 𝕀, ℂ) := ⟨_, hcontH⟩
  have hHpos : ∀ x : 𝕀 × 𝕀, 0 < ρ + (x.2 : ℝ) * (T - ρ) := fun x => by
    have : 0 ≤ (x.2 : ℝ) * (T - ρ) := mul_nonneg x.2.2.1 (by linarith)
    linarith
  have hHz : ∀ x, H x ≠ q := fun x hx => by
    have hg := h.green_extRay (α + (x.1 : ℝ)) (hHpos x)
    have : H x = extRay ψ (α + (x.1 : ℝ)) (ρ + (x.2 : ℝ) * (T - ρ)) := rfl
    rw [this] at hx
    rw [hx] at hg
    have : 0 ≤ (x.2 : ℝ) * (T - ρ) := mul_nonneg x.2.2.1 (by linarith)
    linarith
  have hHloop : ∀ s, H (0, s) = H (1, s) := fun s => by
    show extRay ψ (α + ((0 : 𝕀) : ℝ)) _ = extRay ψ (α + ((1 : 𝕀) : ℝ)) _
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, add_zero, extRay_add_one]
  have hT : (0 : ℝ) < T := hTpos
  have h1 : windingNumber (circ h hρ α) q = windingNumber (circ h hT α) q :=
    windingNumber_eq_of_homotopy H hHz hHloop (fun t => by
        show extRay ψ _ ρ = extRay ψ _ _
        simp) (fun t => by
        show extRay ψ _ T = extRay ψ _ _
        simp)
  -- the leash against the identity circle
  let u : C(𝕀, ℂ) := ⟨fun t => Complex.exp (((2 * π * (α + (t : ℝ)) : ℝ) : ℂ) * I + (T : ℂ)),
    by fun_prop⟩
  have hu_norm : ∀ t, ‖u t‖ = Real.exp T := fun t => norm_exp_ray _ _
  have hcirc_u : ∀ t, circ h hT α t = ψ (u t) := fun t => rfl
  have hu_loop : u 0 = u 1 := by
    show Complex.exp _ = Complex.exp _
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-1, by simp; ring⟩
  have h2 : windingNumber (circ h hT α) q = windingNumber u q := by
    refine windingNumber_eq_of_leash _ _ q (circ_loop h hT α) hu_loop (fun t => ?_)
    rw [hcirc_u t]
    have hut : 1 < ‖u t‖ := by
      rw [hu_norm]; exact Real.one_lt_exp_iff.2 hTpos
    have hbig : R' < ‖u t‖ := by rw [hu_norm]; exact hTR
    have hne : u t ≠ 0 := norm_pos_iff.1 (by linarith)
    have hψ := hR' (u t) hbig
    have : ‖ψ (u t) - u t‖ < (1 / 4) * ‖u t‖ := by
      have : ψ (u t) - u t = u t * (ψ (u t) / u t - 1) := by field_simp
      rw [this, norm_mul]
      have hn := norm_pos_iff.2 hne
      nlinarith
    have h3 : ‖u t‖ / 2 < ‖u t - q‖ := by
      have := norm_sub_norm_le (u t) q
      rw [hu_norm] at *
      linarith
    linarith
  -- the identity circle
  have hh : (Complex.exp (((2 * π * α : ℝ) : ℂ) * I)) ≠ 0 := Complex.exp_ne_zero _
  have hu_aff : ∀ t, u t = 0 + Complex.exp (((2 * π * α : ℝ) : ℂ) * I) *
      circleLoop 0 (Real.exp T) 1 t := fun t => by
    rw [circleLoop_apply]
    show Complex.exp _ = _
    rw [Complex.ofReal_exp, zero_add, zero_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have hqn : ‖(Complex.exp (((2 * π * α : ℝ) : ℂ) * I))⁻¹ * q - 0‖ < |Real.exp T| := by
    rw [sub_zero, norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one, one_mul,
      abs_of_pos (Real.exp_pos T)]
    have : 0 ≤ ‖q‖ := norm_nonneg q
    linarith
  have h3 : windingNumber u q = 1 := by
    have := windingNumber_affine (circleLoop 0 (Real.exp T) 1)
      ((Complex.exp (((2 * π * α : ℝ) : ℂ) * I))⁻¹ * q) 0 hh u hu_aff
    rw [zero_add, mul_inv_cancel_left₀ hh] at this
    rw [this]
    simpa using windingNumber_circleLoop_of_lt 0 (R := Real.exp T) 1 hqn
  rw [h1, h2, h3]

/-! ## Radial sets reach infinity -/

lemma IsExtCoord.isPreconnected_radial (h : IsExtCoord G ψ) (φ : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    IsPreconnected (extRay ψ φ '' Ici s₀) :=
  isPreconnected_Ici.image _ ((h.extRay_continuousOn φ).mono fun _ hs => lt_of_lt_of_le hs₀ hs)

lemma IsExtCoord.not_isBounded_radial (h : IsExtCoord G ψ) (φ : ℝ) {s₀ : ℝ}
    (hs₀ : 0 < s₀) : ¬ Bornology.IsBounded (extRay ψ φ '' Ici s₀) := by
  intro hb
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  obtain ⟨R', hR'⟩ := h.asymp (1 / 2) (by norm_num)
  set M : ℝ := max (max R' (2 * C)) 0 + 1 with hM
  have hMpos : 0 < M := by
    have := le_max_right (max R' (2 * C)) 0; linarith
  set s : ℝ := max s₀ (Real.log M) with hs
  have hspos : 0 < s := lt_of_lt_of_le hs₀ (le_max_left _ _)
  have hexp : M ≤ Real.exp s := by
    calc M = Real.exp (Real.log M) := (Real.exp_log hMpos).symm
      _ ≤ Real.exp s := Real.exp_le_exp.2 (le_max_right _ _)
  have hmem : extRay ψ φ s ∈ extRay ψ φ '' Ici s₀ := ⟨s, mem_Ici.2 (le_max_left _ _), rfl⟩
  have hbound := hC _ hmem
  set w : ℂ := Complex.exp (((2 * π * φ : ℝ) : ℂ) * I + (s : ℂ)) with hw
  have hwn : ‖w‖ = Real.exp s := norm_exp_ray _ _
  have hR : R' < ‖w‖ := by
    rw [hwn]
    have := le_max_left R' (2 * C); have := le_max_left (max R' (2 * C)) 0
    linarith
  have hψ := hR' w hR
  have hwne : w ≠ 0 := norm_pos_iff.1 (by rw [hwn]; exact Real.exp_pos s)
  have hlow : ‖w‖ / 2 < ‖ψ w‖ := by
    have h1 : ψ w = w * (ψ w / w) := by field_simp
    have h2 : (1 : ℝ) / 2 < ‖ψ w / w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (ψ w / w)
      rw [norm_one, norm_sub_rev] at this
      linarith
    calc ‖w‖ / 2 = ‖w‖ * (1 / 2) := by ring
      _ < ‖w‖ * ‖ψ w / w‖ := by
        apply mul_lt_mul_of_pos_left h2; rw [hwn]; exact Real.exp_pos s
      _ = ‖ψ w‖ := by rw [← norm_mul, ← h1]
  have : extRay ψ φ s = ψ w := rfl
  rw [this] at hbound
  have h3 := le_max_right R' (2 * C)
  have h4 := le_max_left (max R' (2 * C)) 0
  rw [hwn] at hlow
  linarith

/-! ## The sum of the two arcs -/

/-- The arc of the equipotential back from angle `θ₂` to angle `θ₁ + 1 ≡ θ₁`. -/
def arcPathB (h : IsExtCoord G ψ) {ρ : ℝ} (hρ : 0 < ρ) (θ₁ θ₂ : ℝ) :
    Path (extRay ψ θ₂ ρ) (extRay ψ θ₁ ρ) :=
  (arcPath h hρ θ₂ (θ₁ + 1)).cast rfl (extRay_add_one ψ θ₁ ρ).symm

lemma arcPathB_apply (h : IsExtCoord G ψ) {ρ : ℝ} (hρ : 0 < ρ) (θ₁ θ₂ : ℝ) (t : 𝕀) :
    arcPathB h hρ θ₁ θ₂ t = extRay ψ (θ₂ + (t : ℝ) * (θ₁ + 1 - θ₂)) ρ := rfl

/-- The changes of logarithm along the two arcs add up to the one along the whole equipotential. -/
lemma IsExtCoord.logChange_arcs (h : IsExtCoord G ψ) {ρ : ℝ} (hρ : 0 < ρ) {θ₁ θ₂ : ℝ}
    (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) {q : ℂ} (hq : ∀ x : ℝ, extRay ψ x ρ ≠ q) :
    logChange (arcPath h hρ θ₁ θ₂).toContinuousMap q +
      logChange (arcPathB h hρ θ₁ θ₂).toContinuousMap q = logChange (circ h hρ θ₁) q := by
  obtain ⟨L, hL⟩ := exists_lift (circ h hρ θ₁) (fun t => hq _)
  set d : ℝ := θ₂ - θ₁ with hd
  have hd0 : 0 < d := by linarith
  have hd1 : d < 1 := by linarith
  let τA : 𝕀 → 𝕀 := fun t => ⟨(t : ℝ) * d, mul_nonneg t.2.1 hd0.le, by nlinarith [t.2.2]⟩
  let τB : 𝕀 → 𝕀 := fun t => ⟨d + (t : ℝ) * (1 - d), by nlinarith [t.2.1],
    by nlinarith [t.2.2]⟩
  have hτA : Continuous τA := by
    refine Continuous.subtype_mk ?_ _; fun_prop
  have hτB : Continuous τB := by
    refine Continuous.subtype_mk ?_ _; fun_prop
  have hA := logChange_eq_of_lift (arcPath h hρ θ₁ θ₂).toContinuousMap q
    (L := fun t => L (τA t)) (L.continuous.comp hτA) (fun t => by
      have := hL (τA t)
      rw [circ_apply] at this
      have e : θ₁ + ((τA t : 𝕀) : ℝ) = θ₁ + (t : ℝ) * (θ₂ - θ₁) := by
        simp only [τA, hd]
      rw [e] at this
      exact this)
  have hB := logChange_eq_of_lift (arcPathB h hρ θ₁ θ₂).toContinuousMap q
    (L := fun t => L (τB t)) (L.continuous.comp hτB) (fun t => by
      have := hL (τB t)
      rw [circ_apply] at this
      have e : θ₁ + ((τB t : 𝕀) : ℝ) = θ₂ + (t : ℝ) * (θ₁ + 1 - θ₂) := by
        simp only [τB, hd]; ring
      rw [e] at this
      exact this)
  rw [logChange_eq_of_lift (circ h hρ θ₁) q L.continuous hL, hA, hB]
  have e1 : τA 0 = 0 := Subtype.ext (by simp [τA])
  have e2 : τB 1 = 1 := Subtype.ext (by simp [τB])
  have e3 : τA 1 = τB 0 := Subtype.ext (by simp [τA, τB])
  simp only [e1, e2, e3]
  ring

/-! ## Avoiding a point of the exterior -/

lemma path_trans_ne {x y w q : ℂ} (γ : Path x y) (δ : Path y w) (hγ : ∀ t, γ t ≠ q)
    (hδ : ∀ t, δ t ≠ q) : ∀ t, (γ.trans δ) t ≠ q := by
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact hγ _
  · exact hδ _

lemma path_trans_cases {x y w : ℂ} (γ : Path x y) (δ : Path y w) (t : 𝕀) :
    (∃ u, (γ.trans δ) t = γ u) ∨ ∃ u, (γ.trans δ) t = δ u := by
  rw [Path.trans_apply]
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

lemma ne_int_of_mem_Ioo {x : ℝ} (m : ℤ) (h0 : (m : ℝ) < x) (h1 : x < m + 1) (k : ℤ) :
    x ≠ k := by
  intro hx
  rw [hx] at h0 h1
  have a : m < k := by exact_mod_cast h0
  have b : k < m + 1 := by exact_mod_cast h1
  omega

lemma IsExtCoord.rayPath_ne (h : IsExtCoord G ψ) {z : ℂ} {θ ρ : ℝ} (hρ : 0 < ρ)
    (hz : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 z)) (hzK : G z = 0) {φ s : ℝ} (hs : 0 < s)
    (hang : ∀ k : ℤ, θ ≠ φ + k) (t : 𝕀) : rayPath h hρ hz t ≠ extRay ψ φ s := by
  rcases rayPath_cases h hρ hz t with h1 | ⟨s', hs', h1⟩
  · rw [h1]; intro heq; have := h.green_extRay φ hs; rw [← heq, hzK] at this; exact absurd this hs.ne
  · rw [h1]; exact h.extRay_ne_of_angle hs' hs hang

lemma IsExtCoord.arcPath_ne (h : IsExtCoord G ψ) {ρ : ℝ} (hρ : 0 < ρ) {α β : ℝ}
    (hαβ : α ≤ β) {φ s : ℝ} (hs : 0 < s)
    (hang : s ≠ ρ ∨ ∀ x ∈ Icc α β, ∀ k : ℤ, x ≠ φ + k) (t : 𝕀) :
    arcPath h hρ α β t ≠ extRay ψ φ s := by
  rw [arcPath_apply]
  rcases hang with hne | hang
  · exact h.extRay_ne_of_potential hρ hs (Ne.symm hne)
  · refine h.extRay_ne_of_angle hρ hs (hang _ ⟨?_, ?_⟩)
    · nlinarith [t.2.1]
    · nlinarith [t.2.2]

/-! ## The separation theorem -/

/-- **Two rays landing at one point separate the exterior sectors.** If the rays of angles
`θ₁ < θ₂ < θ₁ + 1` land at the same point `z`, no path from a point of the sector
`θ₁ < φ₁ < θ₂` to a point of the sector `θ₂ < φ₂ < θ₁ + 1` avoids the two rays and `z`. -/
theorem IsExtCoord.rays_separate (h : IsExtCoord G ψ) {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂)
    (h21 : θ₂ < θ₁ + 1) {z : ℂ} (hz₁ : Tendsto (extRay ψ θ₁) (𝓝[>] 0) (𝓝 z))
    (hz₂ : Tendsto (extRay ψ θ₂) (𝓝[>] 0) (𝓝 z)) {φ₁ φ₂ s₁ s₂ : ℝ}
    (hφ₁ : θ₁ < φ₁ ∧ φ₁ < θ₂) (hφ₂ : θ₂ < φ₂ ∧ φ₂ < θ₁ + 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (p : C(𝕀, ℂ)) (hp0 : p 0 = extRay ψ φ₁ s₁) (hp1 : p 1 = extRay ψ φ₂ s₂)
    (hpz : ∀ t, p t ≠ z) (hp₁ : ∀ t, ∀ s : ℝ, 0 < s → p t ≠ extRay ψ θ₁ s)
    (hp₂ : ∀ t, ∀ s : ℝ, 0 < s → p t ≠ extRay ψ θ₂ s) : False := by
  have hzK : G z = 0 := h.landing_green hz₁
  -- a potential above everything on the path
  obtain ⟨M, hM⟩ := (isCompact_univ (X := 𝕀)).exists_bound_of_continuousOn
    (f := fun t => G (p t))
    (h.cont.comp p.continuous).continuousOn
  set ρ : ℝ := max (max s₁ s₂) M + 1 with hρdef
  have hρ1 : s₁ < ρ := by have := le_max_left (max s₁ s₂) M; have := le_max_left s₁ s₂; linarith
  have hρ2 : s₂ < ρ := by have := le_max_left (max s₁ s₂) M; have := le_max_right s₁ s₂; linarith
  have hρ : 0 < ρ := lt_trans hs₁ hρ1
  have hρp : ∀ t, G (p t) < ρ := fun t => by
    have := hM t (mem_univ t)
    have := le_max_right (max s₁ s₂) M
    have := le_abs_self (G (p t))
    rw [Real.norm_eq_abs] at *
    linarith
  -- the angles
  have hA1 : ∀ k : ℤ, θ₁ ≠ φ₁ + k := fun k hk => ne_int_of_mem_Ioo (-1) (by push_cast; linarith)
    (by push_cast; linarith) k (by linarith)
  have hA2 : ∀ k : ℤ, θ₂ ≠ φ₁ + k := fun k hk => ne_int_of_mem_Ioo 0 (by push_cast; linarith)
    (by push_cast; linarith) k (by linarith)
  have hB1 : ∀ k : ℤ, θ₁ ≠ φ₂ + k := fun k hk => ne_int_of_mem_Ioo (-1) (by push_cast; linarith)
    (by push_cast; linarith) k (by linarith)
  have hB2 : ∀ k : ℤ, θ₂ ≠ φ₂ + k := fun k hk => ne_int_of_mem_Ioo (-1) (by push_cast; linarith)
    (by push_cast; linarith) k (by linarith)
  have hAarcB : ∀ x ∈ Icc θ₂ (θ₁ + 1), ∀ k : ℤ, x ≠ φ₁ + k := fun x hx k hk =>
    ne_int_of_mem_Ioo 0 (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2]) k
      (by linarith)
  have hBarcA : ∀ x ∈ Icc θ₁ θ₂, ∀ k : ℤ, x ≠ φ₂ + k := fun x hx k hk =>
    ne_int_of_mem_Ioo (-1) (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2]) k
      (by linarith)
  -- the paths
  let r₁ := rayPath h hρ hz₁
  let r₂ := rayPath h hρ hz₂
  let aA := arcPath h hρ θ₁ θ₂
  let aB := arcPathB h hρ θ₁ θ₂
  let C₁ : Path z z := (r₁.trans aA).trans r₂.symm
  let C₂ : Path z z := (r₂.trans aB).trans r₁.symm
  have hl₁ : C₁.toContinuousMap 0 = C₁.toContinuousMap 1 := by simp [C₁]
  have hl₂ : C₂.toContinuousMap 0 = C₂.toContinuousMap 1 := by simp [C₂]
  -- avoidance of the two test points
  have hr₁s : ∀ {φ s : ℝ}, 0 < s → (∀ k : ℤ, θ₁ ≠ φ + k) → ∀ t, r₁ t ≠ extRay ψ φ s :=
    fun hs hang t => h.rayPath_ne hρ hz₁ hzK hs hang t
  have hr₂s : ∀ {φ s : ℝ}, 0 < s → (∀ k : ℤ, θ₂ ≠ φ + k) → ∀ t, r₂ t ≠ extRay ψ φ s :=
    fun hs hang t => h.rayPath_ne hρ hz₂ hzK hs hang t
  -- the test points a and b
  set a : ℂ := extRay ψ φ₁ s₁ with ha
  set b : ℂ := extRay ψ φ₂ s₂ with hb
  have hC₁ne : ∀ {φ s : ℝ}, 0 < s → (∀ k : ℤ, θ₁ ≠ φ + k) → (∀ k : ℤ, θ₂ ≠ φ + k) →
      (s ≠ ρ ∨ ∀ x ∈ Icc θ₁ θ₂, ∀ k : ℤ, x ≠ φ + k) → ∀ t, C₁ t ≠ extRay ψ φ s := by
    intro φ s hs ha1 ha2 harc
    exact path_trans_ne (r₁.trans aA) r₂.symm
      (path_trans_ne r₁ aA (hr₁s hs ha1) (fun t => h.arcPath_ne hρ h12.le hs harc t))
      (fun t => hr₂s hs ha2 _)
  have hC₂ne : ∀ {φ s : ℝ}, 0 < s → (∀ k : ℤ, θ₁ ≠ φ + k) → (∀ k : ℤ, θ₂ ≠ φ + k) →
      (s ≠ ρ ∨ ∀ x ∈ Icc θ₂ (θ₁ + 1), ∀ k : ℤ, x ≠ φ + k) → ∀ t, C₂ t ≠ extRay ψ φ s := by
    intro φ s hs ha1 ha2 harc
    exact path_trans_ne (r₂.trans aB) r₁.symm
      (path_trans_ne r₂ aB (hr₂s hs ha2)
        (fun t => h.arcPath_ne hρ (by linarith : θ₂ ≤ θ₁ + 1) hs harc t))
      (fun t => hr₁s hs ha1 _)
  have hC₁a : ∀ t, C₁ t ≠ a := hC₁ne hs₁ hA1 hA2 (Or.inl (ne_of_lt hρ1))
  have hC₂a : ∀ t, C₂ t ≠ a := hC₂ne hs₁ hA1 hA2 (Or.inl (ne_of_lt hρ1))
  have hr₁a := hr₁s hs₁ hA1
  have hr₂a := hr₂s hs₁ hA2
  have haA : ∀ t, aA t ≠ a := fun t =>
    h.arcPath_ne hρ h12.le hs₁ (Or.inl (ne_of_lt hρ1)) t
  have haB : ∀ t, aB t ≠ a := fun t =>
    h.arcPath_ne hρ (by linarith : θ₂ ≤ θ₁ + 1) hs₁ (Or.inl (ne_of_lt hρ1)) t
  have hlC₁ : logChange C₁.toContinuousMap a = logChange r₁.toContinuousMap a +
      logChange aA.toContinuousMap a - logChange r₂.toContinuousMap a := by
    have e1 := logChange_trans (r₁.trans aA) r₂.symm (path_trans_ne _ _ hr₁a haA)
      (fun t => hr₂a _)
    have e2 := logChange_trans r₁ aA hr₁a haA
    have e3 := logChange_symm r₂ hr₂a
    show logChange ((r₁.trans aA).trans r₂.symm).toContinuousMap a = _
    rw [e1, e2, e3]; ring
  have hlC₂ : logChange C₂.toContinuousMap a = logChange r₂.toContinuousMap a +
      logChange aB.toContinuousMap a - logChange r₁.toContinuousMap a := by
    have e1 := logChange_trans (r₂.trans aB) r₁.symm (path_trans_ne _ _ hr₂a haB)
      (fun t => hr₁a _)
    have e2 := logChange_trans r₂ aB hr₂a haB
    have e3 := logChange_symm r₁ hr₁a
    show logChange ((r₂.trans aB).trans r₁.symm).toContinuousMap a = _
    rw [e1, e2, e3]; ring
  have hcircq : ∀ x : ℝ, extRay ψ x ρ ≠ a := fun x =>
    h.extRay_ne_of_potential hρ hs₁ (ne_of_gt hρ1)
  have harcs := h.logChange_arcs hρ h12 h21 hcircq
  have hcirc_wind : windingNumber (circ h hρ θ₁) a = 1 :=
    h.windingNumber_circ hρ θ₁ (by rw [ha, h.green_extRay φ₁ hs₁]; exact hρ1)
  have hcirc_log : logChange (circ h hρ θ₁) a = 1 * (2 * π * I) := by
    have := logChange_eq_windingNumber (circ h hρ θ₁) (fun t => hcircq _) (circ_loop h hρ θ₁)
    rw [this, hcirc_wind]; simp
  have hw₁ : logChange C₁.toContinuousMap a =
      (windingNumber C₁.toContinuousMap a : ℂ) * (2 * π * I) :=
    logChange_eq_windingNumber _ hC₁a hl₁
  have hw₂ : logChange C₂.toContinuousMap a =
      (windingNumber C₂.toContinuousMap a : ℂ) * (2 * π * I) :=
    logChange_eq_windingNumber _ hC₂a hl₂
  have hsum : (windingNumber C₁.toContinuousMap a : ℂ) +
      (windingNumber C₂.toContinuousMap a : ℂ) = 1 := by
    have hmain : ((windingNumber C₁.toContinuousMap a : ℂ) +
        (windingNumber C₂.toContinuousMap a : ℂ)) * (2 * π * I) = 1 * (2 * π * I) := by
      rw [add_mul, ← hw₁, ← hw₂, hlC₁, hlC₂, ← hcirc_log, ← harcs]; ring
    exact mul_right_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) hmain
  have hsumZ : windingNumber C₁.toContinuousMap a + windingNumber C₂.toContinuousMap a = 1 := by
    exact_mod_cast hsum
  -- the radial sets
  have hw₂zero : windingNumber C₂.toContinuousMap a = 0 := by
    refine windingNumber_eq_zero_of_not_isBounded C₂.toContinuousMap hl₂
      (S := extRay ψ φ₁ '' Ici s₁) (h.isPreconnected_radial φ₁ hs₁)
      (h.not_isBounded_radial φ₁ hs₁) ?_ ⟨s₁, self_mem_Ici, rfl⟩
    rintro _ ⟨s, hs, rfl⟩ t
    exact hC₂ne (lt_of_lt_of_le hs₁ hs) hA1 hA2 (Or.inr hAarcB) t
  have hw₁b : windingNumber C₁.toContinuousMap b = 0 := by
    refine windingNumber_eq_zero_of_not_isBounded C₁.toContinuousMap hl₁
      (S := extRay ψ φ₂ '' Ici s₂) (h.isPreconnected_radial φ₂ hs₂)
      (h.not_isBounded_radial φ₂ hs₂) ?_ ⟨s₂, self_mem_Ici, rfl⟩
    rintro _ ⟨s, hs, rfl⟩ t
    exact hC₁ne (lt_of_lt_of_le hs₂ hs) hB1 hB2 (Or.inr hBarcA) t
  -- the path from a to b cannot cross C₁
  have hGarc : ∀ x : ℝ, G (extRay ψ x ρ) = ρ := fun x => h.green_extRay x hρ
  have hpC₁ : ∀ s t, C₁ t ≠ p s := by
    intro s t
    have hrp : ∀ (θ : ℝ) (hθ : θ = θ₁ ∨ θ = θ₂) (u : ℂ) (hu : u = z ∨ ∃ s' : ℝ, 0 < s' ∧
        u = extRay ψ θ s'), u ≠ p s := by
      intro θ hθ u hu hup
      rcases hu with rfl | ⟨s', hs', rfl⟩
      · exact hpz s hup.symm
      · rcases hθ with rfl | rfl
        · exact hp₁ s s' hs' hup.symm
        · exact hp₂ s s' hs' hup.symm
    have harc : ∀ u : ℂ, (∃ x : ℝ, u = extRay ψ x ρ) → u ≠ p s := by
      rintro u ⟨x, rfl⟩ hup
      have := hρp s
      rw [← hup, hGarc] at this
      exact lt_irrefl _ this
    show ((r₁.trans aA).trans r₂.symm) t ≠ p s
    rcases path_trans_cases (r₁.trans aA) r₂.symm t with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [hu]
      rcases path_trans_cases r₁ aA u with ⟨v, hv⟩ | ⟨v, hv⟩
      · rw [hv]; exact hrp θ₁ (Or.inl rfl) _ (rayPath_cases h hρ hz₁ v)
      · rw [hv]; exact harc _ ⟨_, arcPath_apply h hρ θ₁ θ₂ v⟩
    · rw [hu]
      show r₂ (unitInterval.symm u) ≠ p s
      exact hrp θ₂ (Or.inr rfl) _ (rayPath_cases h hρ hz₂ _)
  have hconst := windingNumber_eq_of_path C₁.toContinuousMap hl₁ p hpC₁
  rw [hp0, hp1] at hconst
  have h1a : windingNumber C₁.toContinuousMap a = 1 := by rw [hw₂zero] at hsumZ; omega
  rw [h1a, hw₁b] at hconst
  exact absurd hconst (by norm_num)

/-! ## The statement for `c ∈ M` -/

/-- The union of the two rays of angles `θ₁, θ₂` and their common landing point `z`. -/
def rayGraph (ψ : ℂ → ℂ) (θ₁ θ₂ : ℝ) (z : ℂ) : Set ℂ :=
  {w | w = z ∨ ∃ s : ℝ, 0 < s ∧ (w = extRay ψ θ₁ s ∨ w = extRay ψ θ₂ s)}

/-- No path in `ℂ ∖ Γ` joins `a` to `b`. -/
def NoPathAvoiding (Γ : Set ℂ) (a b : ℂ) : Prop :=
  ¬ ∃ p : C(𝕀, ℂ), p 0 = a ∧ p 1 = b ∧ ∀ t, p t ∉ Γ

lemma IsExtCoord.noPathAvoiding_rayGraph (h : IsExtCoord G ψ) {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂)
    (h21 : θ₂ < θ₁ + 1) {z : ℂ} (hz₁ : Tendsto (extRay ψ θ₁) (𝓝[>] 0) (𝓝 z))
    (hz₂ : Tendsto (extRay ψ θ₂) (𝓝[>] 0) (𝓝 z)) {φ₁ φ₂ s₁ s₂ : ℝ} (hφ₁ : θ₁ < φ₁ ∧ φ₁ < θ₂)
    (hφ₂ : θ₂ < φ₂ ∧ φ₂ < θ₁ + 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    NoPathAvoiding (rayGraph ψ θ₁ θ₂ z) (extRay ψ φ₁ s₁) (extRay ψ φ₂ s₂) := by
  rintro ⟨p, hp0, hp1, hp⟩
  refine h.rays_separate h12 h21 hz₁ hz₂ hφ₁ hφ₂ hs₁ hs₂ p hp0 hp1
    (fun t ht => hp t (Or.inl ht)) (fun t s hs ht => hp t (Or.inr ⟨s, hs, Or.inl ht⟩))
    (fun t s hs ht => hp t (Or.inr ⟨s, hs, Or.inr ht⟩))

/-! ### The dynamical forms of the lemmas used elsewhere -/

lemma IsInvBottcher.continuousOn_rayG {c : ℂ} (h : IsInvBottcher c ψ) {z : ℂ} {θ : ℝ}
    (hz : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 z)) : ContinuousOn (rayG ψ z θ) (Ici 0) :=
  h.toExt.continuousOn_rayG hz

lemma IsInvBottcher.extRay_eq_iff {c : ℂ} (h : IsInvBottcher c ψ) {θ θ' s s' : ℝ} (hs : 0 < s)
    (hs' : 0 < s') :
    extRay ψ θ s = extRay ψ θ' s' ↔ s = s' ∧ ∃ k : ℤ, θ = θ' + k :=
  h.toExt.extRay_eq_iff hs hs'

lemma IsInvBottcher.extRay_ne_of_angle {c : ℂ} (h : IsInvBottcher c ψ) {θ φ s s' : ℝ}
    (hs : 0 < s) (hs' : 0 < s') (hang : ∀ k : ℤ, θ ≠ φ + k) :
    extRay ψ θ s ≠ extRay ψ φ s' :=
  h.toExt.extRay_ne_of_angle hs hs' hang

/-- The dynamical form. -/
lemma IsInvBottcher.noPathAvoiding_rayGraph {c : ℂ} (h : IsInvBottcher c ψ) {θ₁ θ₂ : ℝ}
    (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) {z : ℂ} (hz₁ : Tendsto (extRay ψ θ₁) (𝓝[>] 0) (𝓝 z))
    (hz₂ : Tendsto (extRay ψ θ₂) (𝓝[>] 0) (𝓝 z)) {φ₁ φ₂ s₁ s₂ : ℝ}
    (hφ₁ : θ₁ < φ₁ ∧ φ₁ < θ₂) (hφ₂ : θ₂ < φ₂ ∧ φ₂ < θ₁ + 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    NoPathAvoiding (rayGraph ψ θ₁ θ₂ z) (extRay ψ φ₁ s₁) (extRay ψ φ₂ s₂) :=
  h.toExt.noPathAvoiding_rayGraph h12 h21 hz₁ hz₂ hφ₁ hφ₂ hs₁ hs₂


end

/-- **Rays landing at one point separate the sectors, for `c ∈ M`.** There is an inverse
Böttcher coordinate `ψ` of `z² + c` such that every rational ray lands on the Julia set, and any
two rays of angles `θ₁ < θ₂ < θ₁ + 1` landing at the same point `z` cut the exterior: a point of
the sector `θ₁ < φ < θ₂` is not joined to a point of the sector `θ₂ < φ < θ₁ + 1` by a path
avoiding the two rays and `z`. -/
theorem rays_landing_together_separate {c : ℂ} (hc : c ∈ MandelbrotSet) :
    ∃ ψ : ℂ → ℂ, IsInvBottcher c ψ ∧
      (∀ q : ℚ, ∃ z ∈ J c, Tendsto (extRay ψ (q : ℝ)) (𝓝[>] 0) (𝓝 z)) ∧
      ∀ (θ₁ θ₂ : ℝ) (z : ℂ), θ₁ < θ₂ → θ₂ < θ₁ + 1 →
        Tendsto (extRay ψ θ₁) (𝓝[>] 0) (𝓝 z) → Tendsto (extRay ψ θ₂) (𝓝[>] 0) (𝓝 z) →
        ∀ φ₁ φ₂ s₁ s₂ : ℝ, θ₁ < φ₁ → φ₁ < θ₂ → θ₂ < φ₂ → φ₂ < θ₁ + 1 → 0 < s₁ → 0 < s₂ →
          NoPathAvoiding (rayGraph ψ θ₁ θ₂ z) (extRay ψ φ₁ s₁) (extRay ψ φ₂ s₂) := by
  obtain ⟨ψ, hψ, hrat⟩ := rational_rays_land hc
  exact ⟨ψ, hψ, hrat, fun θ₁ θ₂ z h12 h21 hz₁ hz₂ φ₁ φ₂ s₁ s₂ hφ₁ hφ₁' hφ₂ hφ₂' hs₁ hs₂ =>
    hψ.toExt.noPathAvoiding_rayGraph h12 h21 hz₁ hz₂ ⟨hφ₁, hφ₁'⟩ ⟨hφ₂, hφ₂'⟩ hs₁ hs₂⟩

end MLC.Quadratic
