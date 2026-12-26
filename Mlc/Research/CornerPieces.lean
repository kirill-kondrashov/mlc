import Mlc.Research.BackwardOrbit
import Mlc.Research.PreperiodicTheorem

/-!
# The pieces next to the rays, and Lemma T if the critical point is not recurrent

A *corner* of depth `m` is the piece of depth `m` of the rays next to a ray `θ₀` of the graph, on the side of the larger angles. By `InnerFamily.near` every
piece that touches the graph is a corner. `f` maps the corners of depth `m + 1` at the ray `i` onto the corner of depth `m` at the ray `σ i`.

* `tendsto_dynRay_pull`: the backward orbit of a point next to a periodic ray that lands at a repelling point tends to the landing point.
* **`InnerFamily.exists_depth_inner`** (Lemma (H) of `docs/plans/preperiodic_rays.md`, section 8.12): if the critical point is in all the domains, and no
  `f^j(0)`, `j ≥ 1`, is in all the pieces `P_n(0)`, then for some `m ≥ 1` the closures of infinitely many of the pieces `P_m(f^j(0))` do not meet the rays.
* **`nonempty_parameterRealization_of_rays_not_recurrent`**, and `nonempty_parameterRealization_of_periodic_rays_not_recurrent` for periodic rays: so Lemma T
  holds at `c` if finitely many rays satisfy the first two conditions and the critical point is not recurrent. No condition on inner pieces is left. That a
  given parameter has such rays is a separate question.

The proof of Lemma (H). If it is false, the critical orbit is from some time `N` on in the corners, for every depth, and it goes through them as `σ` says. The
critical point is in no periodic corner of a large depth `M`, else a `f^p(0)` is in all the pieces `P_n(0)`. So `f` is one-to-one on them, and `f^N(0)` is in
the corners of *all* depths at one periodic ray `i`. The branches of `f^{-pk}` on the corner of depth `M` tend to the landing point `a`. If the points
`f^{N+pk}(0)` accumulate in this corner, then `f^N(0) = a`. If not, they accumulate only on preimages of the landing points, and the orbit falls on a landing
point. Both are excluded.

This is shorter than the proof on paper: neither the shrinking of the corners nor the lemma on two attracting fixed points is used. The proof has no
independent reader.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-! ## The backward orbits at the landing point of a ray -/

/-- The point of the angle `θ + Im ζ/(2π N)` and of the radius `e^{Re ζ/N}`. -/
def rayPull (c : ℂ) (θ N : ℝ) (ζ : ℂ) : ℂ := psiU c (exp (ζ / N + 2 * π * θ * I))

lemma rayPull_eq (c : ℂ) (θ N : ℝ) (ζ : ℂ) : rayPull c θ N ζ = dynRay c (θ + ζ.im / (2 * π) / N) (Real.exp (ζ.re / N)) := by
  have h1 : 2 * π * (θ + ζ.im / (2 * π) / N) = 2 * π * θ + ζ.im / N := by
    rw [mul_add, div_right_comm, mul_div_cancel₀ _ (by positivity)]
  have h2 : ζ / N + 2 * π * θ * I = ((ζ.re / N : ℝ) : ℂ) + ((2 * π * θ + ζ.im / N : ℝ) : ℂ) * I := by
    conv_lhs => rw [← re_add_im ζ]
    push_cast; ring
  unfold rayPull dynRay paraRayPt
  rw [h1, h2, ofReal_exp, ← Complex.exp_add]

/-- **The rays next to a periodic ray.** Let the ray `θ` of `f_c`, `c ∈ M`, with `2^p θ = θ + j` land at a repelling point `a`. Then the points of the angles
`θ + x/2^{pk}` and the radii `s^{1/2^{pk}}` tend to `a` for `k → ∞`, for every `x` and `s > 1`. -/
theorem tendsto_dynRay_pull {c : ℂ} (hc : c ∈ MandelbrotSet) {θ : ℝ} {p : ℕ} {j : ℤ} (hj : (2 : ℝ) ^ p * θ = θ + j) {a : ℂ} (hl : Lands c θ a)
    (hp : 1 ≤ p) (hrep : 1 < ‖deriv ((fc c)^[p]) a‖) (hfix : (fc c)^[p] a = a) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k : ℕ => dynRay c (θ + x / 2 ^ (p * k)) (Real.exp (t / 2 ^ (p * k)))) atTop (𝓝 a) := by
  have hG : eG c = 1 := exp_green_zero_of_mem hc
  obtain ⟨μ, hμ, r, hr, δ, hδ, hE⟩ := iterate_expansion hrep
  have hE' : ∀ z, ‖z - a‖ ≤ r → μ * ‖z - a‖ ≤ ‖(fc c)^[p] z - a‖ := fun z hz => by
    have := hE c (by simpa using hδ) z a hz (by simpa using hr.le)
    rwa [hfix] at this
  set U : Set ℂ := {ζ | 0 < ζ.re} ∩ {ζ | ζ.re < t + 1} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hUc : IsPreconnected U := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt (t + 1))).isPreconnected
  have hexp : ∀ k : ℕ, ∀ ζ ∈ U, 1 < Real.exp (ζ.re / ((2 : ℝ) ^ (p * k))) := fun k ζ hζ => Real.one_lt_exp_iff.2 (div_pos hζ.1 (by positivity))
  have hmem : ∀ k : ℕ, ∀ ζ ∈ U, exp (ζ / ((2 ^ (p * k) : ℝ) : ℂ) + 2 * π * θ * I) ∈ Omc c := fun k ζ hζ => by
    show Real.exp (green_function c 0) < ‖(_ : ℂ)‖
    rw [exp_green_zero_of_mem hc, Complex.norm_exp]
    have : (ζ / ((2 ^ (p * k) : ℝ) : ℂ) + 2 * π * θ * I).re = ζ.re / (2 : ℝ) ^ (p * k) := by
      rw [add_re, div_ofReal_re]; simp
    rw [this]; exact hexp k ζ hζ
  have hzero : ∀ s : ℝ, 0 < s → Tendsto (fun k : ℕ => Real.exp (s / 2 ^ (p * k))) atTop (𝓝[>] 1) := fun s hs => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => Real.one_lt_exp_iff.2 (by positivity)⟩
    have h1 : Tendsto (fun k : ℕ => (2 : ℝ) ^ (p * k)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_id.const_mul_atTop' hp)
    have h2 := (Real.continuous_exp.tendsto 0).comp (h1.const_div_atTop s)
    rwa [Real.exp_zero] at h2
  have key := tendsto_backward_of_isPreconnected (F := (fc c)^[p]) (a := a) hμ hr hE' hUo hUc (g := fun k => rayPull c θ (2 ^ (p * k)))
    (B := max (48 * (1 + ‖c‖)) (Real.exp (t + 1) + 1)) ?_ ?_ ?_ (z₀ := (t : ℂ)) ⟨by simpa using ht, by simp⟩ ?_ 
    (z := t + 2 * π * x * I) ⟨by simpa using ht, by simp⟩
  · refine key.congr fun k => ?_
    simp only [rayPull_eq]
    have h1 : ((t : ℂ) + 2 * π * x * I).re = t := by simp
    have h2 : ((t : ℂ) + 2 * π * x * I).im = 2 * π * x := by simp
    rw [h1, h2, mul_div_cancel_left₀ _ (by positivity)]
  · intro k
    exact (differentiableOn_psiU c).comp (by fun_prop) fun ζ hζ => hmem k ζ hζ
  · intro k ζ hζ
    refine norm_le_of_green_le c ?_
    show green_function c (rayPull c θ (2 ^ (p * k)) ζ) ≤ t + 1
    rw [rayPull_eq, green_dynRay (by rw [exp_green_zero_of_mem hc]; exact hexp k ζ hζ), Real.log_exp]
    exact (div_le_self hζ.1.le (one_le_pow₀ one_le_two)).trans hζ.2.le
  · intro k ζ hζ
    show (fc c)^[p] (rayPull c θ (2 ^ (p * (k + 1))) ζ) = rayPull c θ (2 ^ (p * k)) ζ
    rw [rayPull_eq, rayPull_eq, iterate_dynRay c p _ _ (by rw [exp_green_zero_of_mem hc]; exact hexp (k + 1) ζ hζ), ← Real.exp_nat_mul]
    have e1 : ((2 ^ p : ℕ) : ℝ) * (ζ.re / 2 ^ (p * (k + 1))) = ζ.re / 2 ^ (p * k) := by
      rw [mul_add, mul_one, pow_add]; push_cast; field_simp
    have e2 : (2 : ℝ) ^ p * (θ + ζ.im / (2 * π) / 2 ^ (p * (k + 1))) = θ + ζ.im / (2 * π) / 2 ^ (p * k) + j := by
      rw [mul_add, hj, mul_add p, mul_one, pow_add]; field_simp; ring
    rw [e1, e2, dynRay_add_int c _ _ (Real.exp_pos _)]
  · refine (hl.comp (hzero t ht)).congr fun k => ?_
    simp [rayPull_eq]

/-! ## The corners -/

variable {W : Set ℂ} {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop} {c : ℂ} {ρ : ℝ}

/-- **The corner** of depth `m` next to the ray `θ₀`, on the side of the larger angles: the piece of depth `m` of the rays next to `θ₀`. -/
def corner (Γ : ℂ → Set ℂ) (Θ : ℝ → Prop) (ρ : ℝ) (m : ℕ) (c : ℂ) (θ₀ : ℝ) : Set ℂ :=
  {z | ∃ η s, θ₀ < η ∧ (∀ u, θ₀ < u → u ≤ η → ¬ Θ (2 ^ m * u)) ∧ eG c < s ∧ s < Real.exp (ρ / 2 ^ m) ∧ z ∈ famPiece Γ ρ m c (dynRay c η s)}

namespace GraphFamily

variable (F : GraphFamily W Γ Θ) (hc : c ∈ W)
include F hc

lemma angle_add_int {φ : ℝ} (k : ℤ) : Θ (φ + k) ↔ Θ φ := by
  have hs : eG c < eG c + 1 := lt_add_one _
  rw [← F.ray c hc _ _ hs, ← F.ray c hc _ _ hs, dynRay_add_int c _ _ (by linarith [eG_pos c])]

lemma angle_double {φ : ℝ} (h : Θ φ) : Θ (2 * φ) := by
  have hs : eG c < eG c + 1 := lt_add_one _
  have h1 := F.inv c hc _ ((F.ray c hc _ _ hs).2 h)
  rw [fc_dynRay hs] at h1
  exact (F.ray c hc _ _ (hs.trans_le (le_self_pow₀ (by linarith [eG_pos c]) two_ne_zero))).1 h1

/-- Two rays next to `θ₀` are in one piece. -/
lemma near_piece {m : ℕ} {θ₀ η s η' s' : ℝ} (h1 : θ₀ < η) (h2 : ∀ u, θ₀ < u → u ≤ η → ¬ Θ (2 ^ m * u)) (hs : eG c < s) (hsρ : s < Real.exp (ρ / 2 ^ m))
    (h1' : θ₀ < η') (h2' : ∀ u, θ₀ < u → u ≤ η' → ¬ Θ (2 ^ m * u)) (hs' : eG c < s') (hsρ' : s' < Real.exp (ρ / 2 ^ m)) :
    dynRay c η' s' ∈ famPiece Γ ρ m c (dynRay c η s) := by
  set R : Set (ℝ × ℝ) := Ioc θ₀ (max η η') ×ˢ Ioo (eG c) (Real.exp (ρ / 2 ^ m)) with hR
  have hRc : IsPreconnected ((fun q : ℝ × ℝ => dynRay c q.1 q.2) '' R) :=
    (isPreconnected_Ioc.prod isPreconnected_Ioo).image _ ((continuousOn_dynRay_snd c).mono fun q hq => ⟨mem_univ _, hq.2.1⟩)
  refine hRc.subset_connectedComponentIn ⟨(η, s), ⟨⟨h1, le_max_left _ _⟩, hs, hsρ⟩, rfl⟩ ?_ ⟨(η', s'), ⟨⟨h1', le_max_right _ _⟩, hs', hsρ'⟩, rfl⟩
  rintro _ ⟨⟨u, t⟩, ⟨⟨hu1, hu2⟩, ht1, ht2⟩, rfl⟩
  refine (F.dynRay_mem_iff hc ht1).2 ⟨ht2, ?_⟩
  rcases le_max_iff.1 hu2 with h | h
  · exact h2 u hu1 h
  · exact h2' u hu1 h

/-- A corner is one piece. -/
lemma corner_eq {m : ℕ} {θ₀ : ℝ} {z : ℂ} (hz : z ∈ corner Γ Θ ρ m c θ₀) : corner Γ Θ ρ m c θ₀ = famPiece Γ ρ m c z := by
  obtain ⟨η, s, h1, h2, h3, h4, h5⟩ := hz
  have e : famPiece Γ ρ m c (dynRay c η s) = famPiece Γ ρ m c z := connectedComponentIn_eq h5
  ext w
  constructor
  · rintro ⟨η', s', g1, g2, g3, g4, g5⟩
    have e' : famPiece Γ ρ m c (dynRay c η s) = famPiece Γ ρ m c (dynRay c η' s') := connectedComponentIn_eq (F.near_piece hc h1 h2 h3 h4 g1 g2 g3 g4)
    rw [← e, e']; exact g5
  · intro hw
    exact ⟨η, s, h1, h2, h3, h4, by rw [e]; exact hw⟩

lemma corner_add_int {m : ℕ} {θ₀ : ℝ} (k : ℤ) : corner Γ Θ ρ m c (θ₀ + k) ⊆ corner Γ Θ ρ m c θ₀ := by
  rintro z ⟨η, s, h1, h2, h3, h4, h5⟩
  refine ⟨η - k, s, by linarith, fun u hu1 hu2 hu => h2 (u + k) (by linarith) (by linarith) ?_, h3, h4, ?_⟩
  · have := (F.angle_add_int hc (φ := 2 ^ m * u) (2 ^ m * k)).2 hu
    push_cast at this
    rwa [← mul_add] at this
  · have := dynRay_add_int c (η - k) k ((eG_pos c).trans h3)
    rw [sub_add_cancel] at this
    rwa [← this]

/-- The corner depends only on the angle modulo `1`. -/
lemma corner_congr {m : ℕ} {θ₀ θ₁ : ℝ} {k : ℤ} (h : θ₁ = θ₀ + k) : corner Γ Θ ρ m c θ₁ = corner Γ Θ ρ m c θ₀ := by
  subst h
  refine Subset.antisymm (F.corner_add_int hc k) ?_
  have := F.corner_add_int (ρ := ρ) hc (m := m) (θ₀ := θ₀ + k) (-k)
  rwa [show θ₀ + (k : ℝ) + ((-k : ℤ) : ℝ) = θ₀ by push_cast; ring] at this

lemma corner_succ_subset (hρ : 0 < ρ) {m : ℕ} {θ₀ : ℝ} : corner Γ Θ ρ (m + 1) c θ₀ ⊆ corner Γ Θ ρ m c θ₀ := by
  rintro z ⟨η, s, h1, h2, h3, h4, h5⟩
  have hD := connectedComponentIn_nonempty_iff.1 ⟨z, h5⟩
  refine ⟨η, s, h1, fun u hu1 hu2 hu => h2 u hu1 hu2 ?_, h3, h4.trans_le (Real.exp_le_exp.2 ?_), (F.base hc hρ).piece_succ_subset hD h5⟩
  · rw [pow_succ']; rw [mul_assoc]; exact F.angle_double hc hu
  · exact div_le_div_of_nonneg_left hρ.le (by positivity) (pow_le_pow_right₀ one_le_two (Nat.le_succ m))

/-- **`f` maps a corner onto a corner.** -/
lemma image_corner (hρ : 0 < ρ) {m : ℕ} {θ₀ : ℝ} (hne : (corner Γ Θ ρ (m + 1) c θ₀).Nonempty) :
    fc c '' corner Γ Θ ρ (m + 1) c θ₀ = corner Γ Θ ρ m c (2 * θ₀) := by
  obtain ⟨z, η, s, h1, h2, h3, h4, h5⟩ := hne
  have hD : dynRay c η s ∈ (F.base hc hρ).domain (m + 1) := connectedComponentIn_nonempty_iff.1 ⟨z, h5⟩
  have hs1 : 1 ≤ s := (one_le_eG c).trans h3.le
  have h0 : dynRay c η s ∈ corner Γ Θ ρ (m + 1) c θ₀ := ⟨η, s, h1, h2, h3, h4, mem_connectedComponentIn hD⟩
  have h0' : fc c (dynRay c η s) ∈ corner Γ Θ ρ m c (2 * θ₀) := by
    have h4' : s ^ 2 < Real.exp (ρ / 2 ^ m) := by
      calc s ^ 2 < Real.exp (ρ / 2 ^ (m + 1)) ^ 2 := by gcongr
        _ = Real.exp (ρ / 2 ^ m) := by rw [← Real.exp_nat_mul]; congr 1; rw [pow_succ]; push_cast; field_simp
    have h3' : eG c < s ^ 2 := h3.trans_le (le_self_pow₀ hs1 two_ne_zero)
    have h2' : ∀ u, 2 * θ₀ < u → u ≤ 2 * η → ¬ Θ (2 ^ m * u) := fun u hu1 hu2 => by
      have := h2 (u / 2) (by linarith) (by linarith)
      rwa [show (2 : ℝ) ^ (m + 1) * (u / 2) = 2 ^ m * u by rw [pow_succ]; ring] at this
    rw [fc_dynRay h3]
    refine ⟨2 * η, s ^ 2, by linarith, h2', h3', h4', mem_connectedComponentIn ?_⟩
    exact (F.dynRay_mem_iff hc h3').2 ⟨h4', h2' _ (by linarith) le_rfl⟩
  rw [F.corner_eq hc h0, F.corner_eq hc h0']
  exact (F.base hc hρ).image_piece_succ hD

/-- The corner is not empty, if the angles of the graph are locally finite. -/
lemma corner_nonempty (hfin : ∀ x z, {φ | Θ φ ∧ x ≤ φ ∧ φ ≤ z}.Finite) (hcM : c ∈ MandelbrotSet) (hρ : 0 < ρ) (m : ℕ) (θ₀ : ℝ) :
    (corner Γ Θ ρ m c θ₀).Nonempty := by
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hF2 : ({x | Θ (2 ^ m * x) ∧ θ₀ ≤ x ∧ x ≤ θ₀ + 1} \ {θ₀}).Finite := by
    refine Finite.sdiff (((hfin (2 ^ m * θ₀) (2 ^ m * (θ₀ + 1))).preimage (f := fun x : ℝ => 2 ^ m * x) fun x _ y _ e =>
      mul_left_cancel₀ h2m.ne' e).subset ?_)
    rintro x ⟨h3, h4, h5⟩
    exact ⟨h3, mul_le_mul_of_nonneg_left h4 h2m.le, mul_le_mul_of_nonneg_left h5 h2m.le⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hF2.isClosed.isOpen_compl θ₀ (fun h => h.2 rfl)
  have hG : eG c = 1 := exp_green_zero_of_mem hcM
  have h2 : ∀ u, θ₀ < u → u ≤ θ₀ + min (ε / 2) 1 → ¬ Θ (2 ^ m * u) := fun u hu1 hu2 hu => by
    have h6 := min_le_left (ε / 2) 1
    have h7 := min_le_right (ε / 2) 1
    exact hball (by rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith) ⟨⟨hu, hu1.le, by linarith⟩, hu1.ne'⟩
  have h1 : θ₀ < θ₀ + min (ε / 2) 1 := by have : 0 < min (ε / 2) 1 := by positivity
                                          linarith
  have h3 : eG c < Real.exp (ρ / 2 ^ m / 2) := by rw [hG]; exact Real.one_lt_exp_iff.2 (by positivity)
  have h4 : Real.exp (ρ / 2 ^ m / 2) < Real.exp (ρ / 2 ^ m) := Real.exp_lt_exp.2 (half_lt_self (by positivity))
  exact ⟨_, _, _, h1, h2, h3, h4, mem_connectedComponentIn ((F.dynRay_mem_iff hc h3).2 ⟨h4, h2 _ h1 le_rfl⟩)⟩

end GraphFamily

/-- **A piece that touches the graph is a corner.** -/
theorem InnerFamily.exists_corner (F : InnerFamily W Γ Θ) (hc : c ∈ W) (hcM : c ∈ MandelbrotSet) (hρ : 0 < ρ) {m : ℕ} {z : ℂ}
    (hz : (c, z) ∈ famDom Γ ρ m) (ht : FamTouch Γ ρ m c z) : ∃ θ₀, Θ θ₀ ∧ z ∈ corner Γ Θ ρ m c θ₀ := by
  have hG0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hcM)
  obtain ⟨x, s, hs, hsρ, hx, hmem⟩ := F.toGraphFamily.exists_ray_mem_piece hc hcM hρ hz
  have e : famPiece Γ ρ m c z = famPiece Γ ρ m c (dynRay c x s) := connectedComponentIn_eq hmem
  have ht' : FamTouch Γ ρ m c (dynRay c x s) := by unfold FamTouch at ht ⊢; rwa [← e]
  obtain ⟨θ₀, η, h1, h2, h3, h4⟩ := F.near hc hρ (by rw [hG0]; positivity) hx hs hsρ ht'
  have e' : famPiece Γ ρ m c (dynRay c x s) = famPiece Γ ρ m c (dynRay c η s) := connectedComponentIn_eq h4
  exact ⟨θ₀, h1, η, s, h2, h3, hs, hsρ, by rw [← e', ← e]; exact mem_connectedComponentIn hz⟩

/-! ## The critical orbit does not stay in the corners -/

namespace GraphFamily

/-- **`f` is one-to-one on a corner without the critical point.** -/
lemma injOn_corner (F : GraphFamily W Γ Θ) (hc : c ∈ W) (hρ : 0 < ρ) {m : ℕ} {θ₀ : ℝ} (hcm : (c, c) ∈ famDom Γ ρ m)
    (h0 : (0 : ℂ) ∉ corner Γ Θ ρ (m + 1) c θ₀) : InjOn (fc c) (corner Γ Θ ρ (m + 1) c θ₀) := by
  intro x hx y hy e
  have hxP := F.corner_eq hc hx
  have hxD : x ∈ (F.base hc hρ).domain (m + 1) := by
    obtain ⟨_, _, _, _, _, _, h5⟩ := hx
    exact connectedComponentIn_subset _ _ h5
  rcases fc_eq_fc_iff.1 e with h | h
  · exact h
  · exfalso
    have hneg : -x ∈ famPiece Γ ρ (m + 1) c x := by
      rw [← hxP]
      have : -x = y := by rw [h, neg_neg]
      rwa [this]
    have h1 := F.value_mem_piece hc hρ hcm hneg
    have h2 : fc c '' famPiece Γ ρ (m + 1) c x = famPiece Γ ρ m c (fc c x) := (F.base hc hρ).image_piece_succ hxD
    rw [← h2, ← hxP] at h1
    obtain ⟨u, hu, hu'⟩ := h1
    have hu0 : u = 0 := by
      have : u ^ 2 = 0 := by rw [fc_eq] at hu'; linear_combination hu'
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    exact h0 (hu0 ▸ hu)

end GraphFamily

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {A : I → ℂ} {E : I → ℝ → ℂ} {p l : ℕ}

/-- **The critical orbit leaves the graph at some depth.** Let finitely many rays of `f_c`, `c ∈ M`, be a saturated system, periodic after `l` steps, let the
critical point be in all the domains, and let no `f^j(0)`, `j ≥ 1`, be in all the pieces `P_n(0)`. Then for some `m ≥ 1` there are infinitely many `j` such
that the closure of the piece of depth `m` at `f^j(0)` does not meet the rays. -/
theorem InnerFamily.exists_depth_inner [Finite I] (F : InnerFamily W (sysGraph σ θ) (SysAngle θ)) (hcW : c ∈ W) (h₀ : RaySystem c σ θ E A)
    (hc : c ∈ MandelbrotSet) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p) (hpre : ∀ i, σ^[p] (σ^[l] i) = σ^[l] i)
    (hl : ∀ i, Lands c (θ i) (A i)) (hρ : 0 < ρ) (hy : ∀ N, (c, (0 : ℂ)) ∈ famDom (sysGraph σ θ) ρ N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ famPiece (sysGraph σ θ) ρ n c 0) :
    ∃ m, 1 ≤ m ∧ ∀ X, ∃ j, X ≤ j ∧ closure (famPiece (sysGraph σ θ) ρ m c ((fc c)^[j] 0)) ∩ sysGraph σ θ c = ∅ := by
  have G := F.toGraphFamily
  set B := G.base hcW hρ with hB
  set K : ℕ → I → Set ℂ := fun m i => corner (sysGraph σ θ) (SysAngle θ) ρ m c (θ i) with hK
  set z : ℕ → ℂ := fun j => (fc c)^[j] 0 with hz
  have hzs : ∀ j, fc c (z j) = z (j + 1) := fun j => (Function.iterate_succ_apply' _ _ _).symm
  have hzD : ∀ j m, (c, z j) ∈ famDom (sysGraph σ θ) ρ m := fun j m => B.iterate_mem_domain (a := m) (i := j) (hy (m + j))
  have hzΓ : ∀ j, z j ∉ sysGraph σ θ c := fun j => (hzD j 0).2
  have hzK : ∀ j, green_function c (z j) = 0 := fun j => by
    rw [hz]; simp only
    rw [PuzzleBase.green_iterate, (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc), mul_zero]
  have hcD : ∀ m, (c, c) ∈ famDom (sysGraph σ θ) ρ m := fun m => by
    have := hzD 1 m
    rwa [show z 1 = c from fc_zero_eq c] at this
  -- the corners
  have hKne : ∀ m i, (K m i).Nonempty := fun m i => G.corner_nonempty hcW F.finite hc hρ m (θ i)
  have hKimg : ∀ m i, fc c '' K (m + 1) i = K m (σ i) := fun m i => by
    obtain ⟨k, hk⟩ := hθ i
    rw [show K m (σ i) = corner (sysGraph σ θ) (SysAngle θ) ρ m c (2 * θ i) from G.corner_congr hcW hk]
    exact G.image_corner hcW hρ (hKne (m + 1) i)
  have hKanti : ∀ m n i, K (m + n) i ⊆ K m i := fun m n i => by
    induction n with
    | zero => exact Subset.rfl
    | succ n ih => exact (G.corner_succ_subset hcW hρ).trans ih
  have hKanti' : ∀ {m n i}, m ≤ n → K n i ⊆ K m i := fun {m n i} h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; exact hKanti m k i
  have hKeq : ∀ {m i j v}, v ∈ K m i → v ∈ K m j → K m i = K m j := fun {m i j v} h1 h2 => by
    show corner _ _ _ _ _ _ = corner _ _ _ _ _ _
    rw [G.corner_eq hcW h1, G.corner_eq hcW h2]
  have hKimg' : ∀ n m i, (fc c)^[n] '' K (m + n) i = K m (σ^[n] i) := fun n => by
    induction n with
    | zero => intro m i; simp
    | succ n ih => intro m i; rw [Function.iterate_succ, image_comp, ← add_assoc, hKimg, ih, Function.iterate_succ_apply]
  -- the critical point leaves the periodic corners
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, ∀ i, σ^[p] i = i → ∀ m, M₀ ≤ m → (0 : ℂ) ∉ K m i := by
    have h1 : ∀ i, ∃ m, σ^[p] i = i → (0 : ℂ) ∉ K m i := fun i => by
      by_contra hcon
      push Not at hcon
      obtain ⟨n, hn⟩ := hfin p hp
      refine hn ?_
      rw [← G.corner_eq hcW (hcon n).2]
      have h2 := mem_image_of_mem ((fc c)^[p]) (hcon (n + p)).2
      rwa [hKimg', (hcon 0).1] at h2
    choose f hf using h1
    obtain ⟨M₀, hM₀⟩ := (finite_range f).bddAbove
    exact ⟨M₀, fun i hi m hm h => hf i hi (hKanti' ((hM₀ (mem_range_self i)).trans hm) h)⟩
  -- two corners that meet at a large depth are equal at all depths
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, ∀ i j v, v ∈ K M₁ i → v ∈ K M₁ j → ∀ m, K m i = K m j := by
    have h1 : ∀ q : I × I, ∃ m, K m q.1 = K m q.2 → ∀ m, K m q.1 = K m q.2 := fun q => by
      by_cases h : ∀ m, K m q.1 = K m q.2
      · exact ⟨0, fun _ => h⟩
      · push Not at h
        obtain ⟨m, hm⟩ := h
        exact ⟨m, fun h' => (hm h').elim⟩
    choose f hf using h1
    obtain ⟨M₁, hM₁⟩ := (finite_range f).bddAbove
    refine ⟨M₁, fun i j v hi hj => hf (i, j) ?_⟩
    have := hM₁ (mem_range_self (i, j))
    exact hKeq (hKanti' this hi) (hKanti' this hj)
  set M := max M₁ (M₀ + 1) with hM
  have hMM₁ : M₁ ≤ M := le_max_left _ _
  have hMM₀ : M₀ + 1 ≤ M := le_max_right _ _
  have hinj : ∀ i, σ^[p] i = i → ∀ m, M ≤ m → InjOn (fc c) (K m i) := fun i hi m hm => by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact G.injOn_corner hcW hρ (hcD n) (hM₀ i hi _ (by omega))
  -- suppose that the pieces of every depth meet the graph from some time on
  by_contra hcon
  push Not at hcon
  have htouch : ∀ m, ∃ X, ∀ j, X ≤ j → ∃ i, z j ∈ K m i := fun m => by
    obtain ⟨X, hX⟩ := hcon (m + 1) (by omega)
    refine ⟨X, fun j hj => ?_⟩
    obtain ⟨g, hg, hgΓ⟩ := hX j hj
    have hsub : famPiece (sysGraph σ θ) ρ (m + 1) c (z j) ⊆ famPiece (sysGraph σ θ) ρ m c (z j) := B.piece_succ_subset (hzD j (m + 1))
    have hgρ : green_function c g ≤ ρ / 2 ^ (m + 1) := by
      refine closure_minimal (t := {w | green_function c w ≤ ρ / 2 ^ (m + 1)}) (fun w hw => ?_)
        (isClosed_le (continuous_green_function c) continuous_const) hg
      exact (B.green_lt_of_mem_domain (connectedComponentIn_subset _ _ hw)).le
    have hlt : ρ / 2 ^ (m + 1) < ρ / 2 ^ m := div_lt_div_of_pos_left hρ (by positivity) (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self m))
    obtain ⟨θ₀, ⟨i, k, rfl⟩, h1⟩ := F.exists_corner hcW hc hρ (hzD j m) ⟨g, closure_mono hsub hg, hgΓ, hgρ.trans_lt hlt⟩
    exact ⟨i, G.corner_add_int hcW k h1⟩
  -- the orbit goes through the corners as `σ` says
  obtain ⟨N₀, hN₀⟩ := htouch (M + 1)
  obtain ⟨i₀, hi₀⟩ := hN₀ N₀ le_rfl
  have hfollow : ∀ k, z (N₀ + k) ∈ K M (σ^[k] i₀) := fun k => by
    induction k with
    | zero => exact hKanti M 1 i₀ hi₀
    | succ k ih =>
      obtain ⟨i', hi'⟩ := hN₀ (N₀ + k) (by omega)
      have h1 := hM₁ i' (σ^[k] i₀) _ (hKanti' (by omega) hi') (hKanti' hMM₁ ih) (M + 1)
      rw [h1] at hi'
      have h2 := mem_image_of_mem (fc c) hi'
      rwa [hKimg, hzs, ← Function.iterate_succ_apply' σ k i₀] at h2
  obtain ⟨N, i, hi, hN⟩ : ∃ N i, σ^[p] i = i ∧ ∀ k, z (N + k) ∈ K M (σ^[k] i) := ⟨N₀ + l, σ^[l] i₀, hpre i₀, fun k => by
    have := hfollow (k + l)
    rwa [Function.iterate_add_apply, show N₀ + (k + l) = N₀ + l + k by omega] at this⟩
  have hper : ∀ k, σ^[p] (σ^[k] i) = σ^[k] i := fun k => by rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hi]
  -- so it is in the corners of all depths
  have hall : ∀ n k, z (N + k) ∈ K (M + n) (σ^[k] i) := fun n => by
    induction n with
    | zero => exact hN
    | succ n ih =>
      intro k
      have h1 := ih (k + 1)
      rw [Function.iterate_succ_apply', ← hKimg, ← add_assoc, ← hzs] at h1
      obtain ⟨u, hu, hu'⟩ := h1
      rwa [← hinj _ (hper k) M le_rfl (hKanti' (by omega) hu) (hN k) hu']
  have hperk : ∀ k, σ^[p * k] i = i := fun k => by rw [Function.iterate_mul]; exact Function.iterate_fixed hi k
  have hw : ∀ k m, M ≤ m → z (N + p * k) ∈ K m i := fun k m hm => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
    have := hall n (p * k)
    rwa [hperk] at this
  -- the backward branches on the corner of depth `M`
  have hinj' : ∀ n i, σ^[p] i = i → InjOn ((fc c)^[n]) (K (M + n) i) := fun n => by
    induction n with
    | zero => intro i _; exact injOn_id _
    | succ n ih =>
      intro i hi x hx y hy e
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at e
      have hm : ∀ {x}, x ∈ K (M + (n + 1)) i → fc c x ∈ K (M + n) (σ i) := fun {x} hx => by
        rw [← hKimg]; exact mem_image_of_mem _ hx
      have hσi : σ^[p] (σ i) = σ i := by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hi]
      exact hinj i hi _ (by omega) hx hy (ih _ hσi (hm hx) (hm hy) e)
  set U := K M i with hU
  have hUP : ∀ m i, IsOpen (K m i) := fun m i => by
    obtain ⟨v, hv⟩ := hKne m i
    show IsOpen (corner _ _ _ _ _ _)
    rw [G.corner_eq hcW hv]; exact B.isOpen_piece m v
  have hUc : IsPreconnected U := by
    obtain ⟨v, hv⟩ := hKne M i
    show IsPreconnected (corner _ _ _ _ _ _)
    rw [G.corner_eq hcW hv]; exact isPreconnected_connectedComponentIn
  set g : ℕ → ℂ → ℂ := fun k => Function.invFunOn ((fc c)^[p * k]) (K (M + p * k) i) with hg
  have himg : ∀ k, (fc c)^[p * k] '' K (M + p * k) i = U := fun k => by rw [hKimg', hperk]
  have hgmem : ∀ k, ∀ v ∈ U, g k v ∈ K (M + p * k) i ∧ (fc c)^[p * k] (g k v) = v := fun k v hv => by
    rw [← himg k] at hv
    exact ⟨Function.invFunOn_mem hv, Function.invFunOn_eq hv⟩
  have hguniq : ∀ k u, u ∈ K (M + p * k) i → g k ((fc c)^[p * k] u) = u := fun k u hu => by
    have h1 := hgmem k _ (by rw [← himg k]; exact mem_image_of_mem _ hu)
    exact hinj' _ i hi h1.1 hu h1.2
  have hgd : ∀ k, DifferentiableOn ℂ (g k) U := fun k => by
    have := MLC.Foundations.Riem.differentiableOn_invFunOn (hUP (M + p * k) i) ((differentiable_fc c).iterate (p * k)).differentiableOn (hinj' _ i hi)
    rwa [himg k] at this
  have hbd : ∀ v, green_function c v ≤ ρ → ‖v‖ ≤ max (48 * (1 + ‖c‖)) (Real.exp ρ + 1) := fun v => norm_le_of_green_le c
  have hKρ : ∀ m i, ∀ v ∈ K m i, green_function c v ≤ ρ := fun m i v hv => by
    obtain ⟨_, _, _, _, _, _, h5⟩ := hv
    exact (B.green_lt_of_mem_domain (connectedComponentIn_subset _ _ h5)).le.trans (div_le_self hρ.le (one_le_pow₀ one_le_two))
  have hstep : ∀ k, ∀ v ∈ U, (fc c)^[p] (g (k + 1) v) = g k v := fun k v hv => by
    obtain ⟨h1, h2⟩ := hgmem (k + 1) v hv
    have h3 : (fc c)^[p] (g (k + 1) v) ∈ K (M + p * k) i := by
      have := mem_image_of_mem ((fc c)^[p]) h1
      rwa [mul_add, mul_one, ← add_assoc, hKimg', hi] at this
    rw [← hguniq k _ h3, ← Function.iterate_add_apply, ← Nat.mul_succ, h2]
  -- the landing points
  have hA : ∀ n i, (fc c)^[n] (A i) = A (σ^[n] i) := fun n i => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, h₀.fixed, Function.iterate_succ_apply']
  have hrep : ∀ i, (fc c)^[p] (A (σ^[l] i)) = A (σ^[l] i) ∧ 1 < ‖deriv ((fc c)^[p]) (A (σ^[l] i))‖ := fun i => by
    have := h₀.repelling_tail hp hpre i
    rwa [hA l] at this
  have hrep' : (fc c)^[p] (A i) = A i ∧ 1 < ‖deriv ((fc c)^[p]) (A i)‖ := by
    have := hrep (σ^[p * l - l] i)
    rwa [← Function.iterate_add_apply, show l + (p * l - l) = p * l by have := Nat.le_mul_of_pos_left l hp; omega, hperk] at this
  have hexp : ∀ a, (fc c)^[p] a = a → 1 < ‖deriv ((fc c)^[p]) a‖ → ∃ μ > 1, ∃ r > 0, ∀ x, ‖x - a‖ ≤ r → μ * ‖x - a‖ ≤ ‖(fc c)^[p] x - a‖ :=
    fun a h1 h2 => by
      obtain ⟨μ, hμ, r, hr, δ, hδ, hE⟩ := iterate_expansion h2
      refine ⟨μ, hμ, r, hr, fun x hx => ?_⟩
      have := hE c (by simpa using hδ) x a hx (by simpa using hr.le)
      rwa [h1] at this
  have hAΓ : ∀ i, A i ∈ sysGraph σ θ c := fun i => by rw [h₀.graph_eq]; exact ⟨i, Or.inl rfl⟩
  have hG1 : eG c = 1 := exp_green_zero_of_mem hc
  -- all backward orbits tend to the landing point
  have hlim : ∀ v ∈ U, Tendsto (fun k => g k v) atTop (𝓝 (A i)) := fun v hv => by
    obtain ⟨μ, hμ, r, hr, hE⟩ := hexp _ hrep'.1 hrep'.2
    obtain ⟨-, η, s, h1, h2, h3, h4, -⟩ := hKne M i
    have hs1 : 1 < s := by rwa [hG1] at h3
    have hsU : dynRay c η s ∈ U := ⟨η, s, h1, h2, h3, h4, mem_connectedComponentIn ((G.dynRay_mem_iff hcW h3).2 ⟨h4, h2 _ h1 le_rfl⟩)⟩
    obtain ⟨j, hj⟩ := angle_iterate hθ p i
    rw [hi] at hj
    refine tendsto_backward_of_isPreconnected hμ hr hE (hUP M i) hUc hgd (fun k v hv => hbd _ (hKρ _ _ _ (hgmem k v hv).1)) hstep hsU ?_ hv
    refine (tendsto_dynRay_pull (j := -j) hc (by push_cast; linarith) (hl i) hp hrep'.2 hrep'.1 (η - θ i) (Real.log_pos hs1)).congr fun k => ?_
    obtain ⟨J, hJ⟩ := angle_iterate hθ (p * k) i
    rw [hperk] at hJ
    have h2k : (0 : ℝ) < 2 ^ (p * k) := by positivity
    have hs' : 1 < Real.exp (Real.log s / 2 ^ (p * k)) := Real.one_lt_exp_iff.2 (div_pos (Real.log_pos hs1) h2k)
    have hs'G : eG c < Real.exp (Real.log s / 2 ^ (p * k)) := by rwa [hG1]
    have himgk : (fc c)^[p * k] (dynRay c (θ i + (η - θ i) / 2 ^ (p * k)) (Real.exp (Real.log s / 2 ^ (p * k)))) = dynRay c η s := by
      rw [iterate_dynRay c _ _ _ hs'G, ← Real.exp_nat_mul]
      have e1 : ((2 ^ (p * k) : ℕ) : ℝ) * (Real.log s / 2 ^ (p * k)) = Real.log s := by push_cast; field_simp
      have e2 : (2 : ℝ) ^ (p * k) * (θ i + (η - θ i) / 2 ^ (p * k)) = η + ((-J : ℤ) : ℝ) := by
        rw [mul_add, mul_div_cancel₀ _ h2k.ne']; push_cast; linarith
      rw [e1, Real.exp_log (by linarith), e2, dynRay_add_int c _ _ (by linarith)]
    rw [← himgk]
    refine (hguniq k _ ?_).symm
    have h2' : ∀ u, θ i < u → u ≤ θ i + (η - θ i) / 2 ^ (p * k) → ¬ SysAngle θ (2 ^ (M + p * k) * u) := fun u hu1 hu2 hu => by
      have q1 : 2 ^ (p * k) * (u - θ i) ≤ η - θ i := by
        have : u - θ i ≤ (η - θ i) / 2 ^ (p * k) := by linarith
        rw [le_div_iff₀ h2k] at this; linarith
      have q2 : 0 < 2 ^ (p * k) * (u - θ i) := mul_pos h2k (by linarith)
      refine h2 (θ i + 2 ^ (p * k) * (u - θ i)) (by linarith) (by linarith) ?_
      refine (G.angle_add_int hcW (-(2 ^ M * J))).1 ?_
      have : (2 : ℝ) ^ M * (θ i + 2 ^ (p * k) * (u - θ i)) + ((-(2 ^ M * J) : ℤ) : ℝ) = 2 ^ (M + p * k) * u := by
        rw [pow_add]; push_cast; linear_combination (2 : ℝ) ^ M * hJ
      rwa [this]
    have h1' : θ i < θ i + (η - θ i) / 2 ^ (p * k) := by have : 0 < (η - θ i) / 2 ^ (p * k) := div_pos (by linarith) h2k
                                                         linarith
    have h4' : Real.exp (Real.log s / 2 ^ (p * k)) < Real.exp (ρ / 2 ^ (M + p * k)) := by
      rw [Real.exp_lt_exp, pow_add, ← div_div]
      exact div_lt_div_of_pos_right ((Real.log_lt_iff_lt_exp (by linarith)).2 h4) h2k
    exact ⟨_, _, h1', h2', hs'G, h4', mem_connectedComponentIn ((G.dynRay_mem_iff hcW hs'G).2 ⟨h4', h2' _ h1' le_rfl⟩)⟩
  -- so the orbit does not accumulate in the corner of depth `M`
  have hstep' : ∀ a k, (fc c)^[k] (z a) = z (a + k) := fun a k => by
    show (fc c)^[k] ((fc c)^[a] 0) = (fc c)^[a + k] 0
    rw [← Function.iterate_add_apply, add_comm]
  have hnocl : ∀ v ∈ U, ¬ MapClusterPt v atTop fun k => z (N + p * k) := fun v hv hcl => by
    refine hzΓ N ?_
    rw [eq_of_mapClusterPt_backward (hUP M i) hgd (fun k v hv => hbd _ (hKρ _ _ _ (hgmem k v hv).1)) hv (hlim v hv)
      (w := z N) (fun k => ?_) hcl]
    · exact hAΓ i
    · rw [← hstep']
      exact hguniq k _ (by have := hw 0 (M + p * k) (by omega); rwa [mul_zero, add_zero] at this)
  -- it accumulates on the preimages of the landing points, so it falls on a landing point
  have hbz : ∀ j, ‖z j‖ ≤ max (48 * (1 + ‖c‖)) (Real.exp ρ + 1) := fun j => hbd _ (by rw [hzK]; exact hρ.le)
  have hacc : ∀ v', MapClusterPt v' atTop (fun k => z (N + p * k + (M + l))) → v' ∈ range fun i => A (σ^[l] i) := fun v' hv' => by
    obtain ⟨φ, hφ, hφv⟩ := subseq_tendsto_of_neBot hv'
    obtain ⟨v, -, ψ, hψ, hψv⟩ := (isCompact_closedBall (0 : ℂ) (max (48 * (1 + ‖c‖)) (Real.exp ρ + 1))).tendsto_subseq
      (x := fun n => z (N + p * φ n)) fun n => by simpa using hbz _
    have hvcl : MapClusterPt v atTop fun k => z (N + p * k) :=
      MapClusterPt.of_comp (φ := φ ∘ ψ) (hφ.comp hψ).tendsto_atTop hψv.mapClusterPt
    have hvv' : (fc c)^[M + l] v = v' := by
      refine tendsto_nhds_unique (((continuous_iterate_fc c (M + l)).tendsto v).comp hψv) ((hφv.comp hψ.tendsto_atTop).congr fun n => ?_)
      exact (hstep' _ _).symm
    have hvG : green_function c v = 0 :=
      tendsto_nhds_unique (((continuous_green_function c).tendsto v).comp hψv) (tendsto_const_nhds.congr fun n => (hzK _).symm)
    have hvU : v ∉ U := fun h => hnocl v h hvcl
    have hvD : (c, v) ∉ famDom (sysGraph σ θ) ρ M := fun hD => by
      refine hvU ?_
      have h1 : B.piece M v ∈ 𝓝 v := (B.isOpen_piece M v).mem_nhds (mem_connectedComponentIn hD)
      obtain ⟨n, hn⟩ := (hψv.eventually h1).exists
      have hn : z (N + p * φ (ψ n)) ∈ B.piece M v := hn
      have h2 : z (N + p * φ (ψ n)) ∈ U := hw _ M le_rfl
      show v ∈ corner _ _ _ _ _ _
      rw [G.corner_eq hcW h2]
      show v ∈ B.piece M _
      rw [B.piece_eq_of_mem hn]; exact mem_connectedComponentIn hD
    have hvΓ : (fc c)^[M] v ∈ sysGraph σ θ c := by
      by_contra h
      exact hvD (mem_famDom_iff.2 ⟨by rw [hvG]; positivity, h⟩)
    have hvG' : green_function c ((fc c)^[M] v) = 0 := by rw [PuzzleBase.green_iterate, hvG, mul_zero]
    rw [h₀.graph_eq] at hvΓ
    obtain ⟨i', e | ⟨s, hs, e⟩⟩ := hvΓ
    · refine ⟨i', ?_⟩
      show A (σ^[l] i') = v'
      rw [← hvv', add_comm, Function.iterate_add_apply, e, hA]
    · rw [e, h₀.green i' hs] at hvG'
      exact absurd hvG' (Real.log_pos hs).ne'
  obtain ⟨k, i', hk⟩ := exists_mem_of_mapClusterPt_repelling (F := (fc c)^[p]) (continuous_iterate_fc c p) (X := range fun i => A (σ^[l] i))
    (finite_range _) (by rintro _ ⟨i, rfl⟩; exact ⟨(hrep i).1, hexp _ (hrep i).1 (hrep i).2⟩) (u := fun k => z (N + p * k + (M + l)))
    (fun k => by rw [hstep']; congr 1; ring) (fun k => hbz _) hacc
  exact hzΓ _ (by rw [← hk]; exact hAΓ _)

/-- **Lemma T if the critical point is not recurrent.** Let the rays `θ i` of `f_c`, `c ∈ M`, land at `A i ≠ 0`, with `σ^l(i)` periodic for every `i`. Let the
periodic ones land at repelling points, at least two at every point, and let the system be saturated. In the puzzle of these rays let the critical point be in
all the domains, let no `f^j(0)`, `j ≥ 1`, be in all the pieces `P_n(0)`, and let no `f^j(0)` with a large `j` be in `P_N(0)`. -/
theorem nonempty_parameterRealization_of_rays_not_recurrent [Finite I] [Nonempty I] (hc : c ∈ MandelbrotSet)
    (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p) (hpre : ∀ i, σ^[p] (σ^[l] i) = σ^[l] i) (hl : ∀ i, Lands c (θ i) (A i))
    (hrep : ∀ i, σ^[p] i = i → 1 < ‖deriv ((fc c)^[p]) (A i)‖) (h0 : ∀ i, A i ≠ 0)
    (htwo : ∀ i, σ^[p] i = i → ∃ j, σ^[p] j = j ∧ A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k) (hsat : Saturated σ θ A) (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).piece n 0)
    {N X : ℕ} (hX : ∀ j, X ≤ j → (fc c)^[j] 0 ∉ ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).piece N 0)
    (bud : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := by
  have h₀ := exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0
  obtain ⟨W, Y, F, hcW, -⟩ := h₀.exists_innerFamily hc hθ hp hpre hl hrep htwo hsat hρ hy
  obtain ⟨m, hm, hgood⟩ := F.exists_depth_inner hcW h₀ hc hθ hp hpre hl hρ hy hfin
  exact nonempty_parameterRealization_of_not_recurrent_preperiodic_rays hc hθ hp hpre hl hrep h0 htwo hsat hρ hy hX hm hgood bud

/-- **The same for periodic rays.** Finitely many periodic rays of `f_c`, `c ∈ M`, land at repelling points, at least two at every point. In their puzzle the
critical point is in all the domains, no `f^j(0)`, `j ≥ 1`, is in all the pieces `P_n(0)`, and the critical point is not recurrent. So Lemma T holds at `c`. -/
theorem nonempty_parameterRealization_of_periodic_rays_not_recurrent [Finite I] [Nonempty I] (hc : c ∈ MandelbrotSet)
    (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p) (hper : ∀ i, σ^[p] i = i) (hl : ∀ i, Lands c (θ i) (A i))
    (hrep : ∀ i, 1 < ‖deriv ((fc c)^[p]) (A i)‖) (htwo : ∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k) (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ ((exists_raySystem hc hθ hl hp hrep).base hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ ((exists_raySystem hc hθ hl hp hrep).base hρ).piece n 0)
    {N X : ℕ} (hX : ∀ j, X ≤ j → (fc c)^[j] 0 ∉ ((exists_raySystem hc hθ hl hp hrep).base hρ).piece N 0)
    (bud : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) :=
  have h₀ := exists_raySystem hc hθ hl hp hrep
  nonempty_parameterRealization_of_rays_not_recurrent (l := 0) hc hθ hp hper hl (fun i _ => hrep i) h₀.alpha_ne
    (fun i _ => (htwo i).imp fun j hj => ⟨hper j, hj⟩) (h₀.saturated_of_periodic hp hper) hρ hy hfin hX bud

end

end MLC.Quadratic
