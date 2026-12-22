import Mlc.Research.SixthPairs

/-!
# The parameter rays `L_n`, `R_n` around `1/6` land together, for every `n`

Let `W_0` be the wake of the parameter rays `1/7`, `2/7`, with root `r`, and `L_n`, `R_n` the angles of `SixthPairs`.

* `false_of_ray_in_domain`: a connected open set `Ω` that contains exactly one of the two rays of a pair, with its landing
  point, and exterior points on both sides of the pair, contains a parameter of `M` without `SideData`.
* `exists_sixthNest`: **the parameter rays `L_n`, `R_n` land together** at a point `x_n`, for every `n`. If both landing
  points are in `W_0`, this is `paraRays_land_together`. If exactly one of them is `r`, say the one of `L_n`, the wake of
  the rays `L_n`, `2/7` contains the ray `R_n` and not the ray `L_n`, against `false_of_ray_in_domain`. If both are `r`,
  there is nothing to prove: it is not needed that `x_n ≠ r`.
* `SixthNest.wake_succ_subset`, `SixthNest.sideIn`: the wakes `W_n` decrease, and `c ∈ M ∩ W_n` off a finite set is on the
  side `(L_n, R_n)` of the dynamical rays.
* `exists_sixth_landing`: the ray `1/6` lands at `s = i` or `s = -i`, and `s` is in every `W_n` (`SixthNest.exists_mem_wake`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {r c : ℂ}

/-! ## A pair of rays with one ray in the domain -/

/-- Let `Ω` be a connected open set with a parameter ray `θ` and its landing point, such that the exterior parameters of
`Ω` off this ray are off the rays `θ₁`, `θ₂`. If there are exterior points of `Ω` on both sides of the pair, some parameter
of `M ∩ Ω` off the finite set `S` does not carry `SideData`. The ray `φ₀` is auxiliary. -/
theorem false_of_ray_in_domain {Ω : Set ℂ} (hO : IsOpen Ω) (hc : IsPreconnected Ω) {θ₁ θ₂ θ φ₀ : ℝ}
    (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) {y y₀ : ℂ}
    (hl : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 y)) (hl₀ : Tendsto (paraRay φ₀) (𝓝[>] 1) (𝓝 y₀))
    (hθ : ∀ k : ℤ, θ ≠ φ₀ + k) (hy : y ≠ y₀)
    (hΩ : ∀ r, 1 < r → paraRay θ r ∈ Ω) (hΩ₀ : ∀ r, 1 < r → paraRay φ₀ r ∈ Ω) (hyΩ : y ∈ Ω) (hy₀Ω : y₀ ∈ Ω)
    {S : Set ℂ} (hS : S.Finite)
    (hoff : ∀ c ∈ Ω, c ∉ rayWithLanding (paraRay θ) y → c ∉ MandelbrotSet →
      ∀ ξ r : ℝ, 1 < r → paraRay ξ r = c → ∀ m : ℤ, ξ ≠ θ₁ + m ∧ ξ ≠ θ₂ + m)
    (hA : ∃ φ r : ℝ, 1 < r ∧ θ₁ < φ ∧ φ < θ₂ ∧ paraRay φ r ∈ Ω ∧ paraRay φ r ∉ S ∧
      (∀ k : ℤ, φ ≠ θ + k) ∧ ∀ k : ℤ, φ ≠ φ₀ + k)
    (hB : ∃ φ r : ℝ, 1 < r ∧ θ₂ < φ ∧ φ < θ₁ + 1 ∧ paraRay φ r ∈ Ω ∧ paraRay φ r ∉ S ∧
      (∀ k : ℤ, φ ≠ θ + k) ∧ ∀ k : ℤ, φ ≠ φ₀ + k)
    (hD : ∀ c ∈ Ω, c ∈ MandelbrotSet → c ∉ S → SideData θ₁ θ₂ c) : False := by
  obtain ⟨φA, rA, hrA, hA1, hA2, hAΩ, hAS, hAθ, hA0⟩ := hA
  obtain ⟨φB, rB, hrB, hB1, hB2, hBΩ, hBS, hBθ, hB0⟩ := hB
  have hV := isPreconnected_diff_two_paraRays hO hc hl hl₀ hθ hy hΩ hΩ₀ hyΩ hy₀Ω
    ⟨φA, rA, hrA, hAΩ, hAθ, hA0⟩ hS
  have hmem : ∀ {φ r : ℝ}, 1 < r → (∀ k : ℤ, φ ≠ θ + k) → (∀ k : ℤ, φ ≠ φ₀ + k) → paraRay φ r ∈ Ω →
      paraRay φ r ∉ S → paraRay φ r ∈ Ω \ (rayWithLanding (paraRay θ) y ∪
        rayWithLanding (paraRay φ₀) y₀ ∪ S) := by
    intro φ r hr h1 h2 hΩ hnS
    refine ⟨hΩ, ?_⟩
    rintro (((⟨r', hr', hrr⟩ | hz) | (⟨r', hr', hrr⟩ | hz)) | hz)
    · exact paraRay_ne_of_angle hr hr' h1 hrr.symm
    · exact paraRay_mem hr (hz ▸ mem_mandelbrot_of_paraRay_tendsto hl)
    · exact paraRay_ne_of_angle hr hr' h2 hrr.symm
    · exact paraRay_mem hr (hz ▸ mem_mandelbrot_of_paraRay_tendsto hl₀)
    · exact hnS hz
  have sA : SideOn θ₁ θ₂ θ₁ θ₂ (paraRay φA rA) :=
    Or.inr ⟨paraRay_mem hrA, φA, rA, hrA, rfl, 0, by push_cast; linarith, by push_cast; linarith⟩
  have sB : SideOn θ₁ θ₂ θ₂ (θ₁ + 1) (paraRay φB rB) :=
    Or.inr ⟨paraRay_mem hrB, φB, rB, hrB, rfl, 0, by push_cast; linarith, by push_cast; linarith⟩
  rcases side_clopen h12 h21 hV (fun c hc hcM => hD c hc.1 hcM fun h => hc.2 (Or.inr h))
    (fun c hc => hoff c hc.1 fun h => hc.2 (Or.inl (Or.inl h))) with h | h
  · exact sideOn_disjoint h12 h21 (h _ (hmem hrB hBθ hB0 hBΩ hBS)) sB
  · exact sideOn_disjoint h12 h21 sA (h _ (hmem hrA hAθ hA0 hAΩ hAS))

/-- Nested wakes with one root: the sectors may share a ray. -/
theorem wake_subset_wake_of_le {a b η₁ η₂ : ℝ} {x : ℂ} (ha₁ : Tendsto (paraRay a) (𝓝[>] 1) (𝓝 x))
    (hb₁ : Tendsto (paraRay b) (𝓝[>] 1) (𝓝 x)) (h₁ : Tendsto (paraRay η₁) (𝓝[>] 1) (𝓝 x))
    (h₂ : Tendsto (paraRay η₂) (𝓝[>] 1) (𝓝 x)) (h12 : η₁ < η₂) (ha : a ≤ η₁) (hb : η₂ ≤ b)
    (hba : b < a + 1) : wake η₁ η₂ x ⊆ wake a b x := by
  have h21 : η₂ < η₁ + 1 := by linarith
  have hx := mem_mandelbrot_of_tendsto ha₁
  have hmid : paraRay ((η₁ + η₂) / 2) 2 ∈ wake a b x :=
    paraSector_subset_wake (by linarith) hba hx
      ⟨((η₁ + η₂) / 2, 2), ⟨⟨by linarith, by linarith⟩, by norm_num⟩, rfl⟩
  have hsub : wake η₁ η₂ x ⊆ (paraRayGraph a b x)ᶜ := by
    rintro w hw (rfl | ⟨r, hr, rfl | rfl⟩)
    · exact wake_subset_compl hw (Or.inl rfl)
    · rcases ha.eq_or_lt with rfl | ha
      · exact wake_subset_compl hw (Or.inr ⟨r, hr, Or.inl rfl⟩)
      · refine wake_disjoint_opposite h₁ h₂ h12 h21 (φ := a + 1) ⟨by linarith, by linarith⟩ hr ?_
        have e := paraRay_add_int a 1 hr
        push_cast at e
        rwa [e]
    · rcases hb.eq_or_lt with rfl | hb
      · exact wake_subset_compl hw (Or.inr ⟨r, hr, Or.inr rfl⟩)
      · exact wake_disjoint_opposite h₁ h₂ h12 h21 (φ := b) ⟨by linarith, by linarith⟩ hr hw
  have h := isPreconnected_wake.subset_connectedComponentIn (midpoint_mem_wake h12 h21 hx) hsub
  rwa [← connectedComponentIn_eq hmid] at h

/-- The exterior parameters of a wake are off the rays whose angles are not in its sector. -/
lemma angle_ne_of_mem_wake {η₁ η₂ : ℝ} {x : ℂ} (h₁ : Tendsto (paraRay η₁) (𝓝[>] 1) (𝓝 x))
    (h₂ : Tendsto (paraRay η₂) (𝓝[>] 1) (𝓝 x)) (h12 : η₁ < η₂) (h21 : η₂ < η₁ + 1) {c : ℂ}
    (hc : c ∈ wake η₁ η₂ x) (hcM : c ∉ MandelbrotSet) {ξ r : ℝ} (hr : 1 < r) (hcr : paraRay ξ r = c) {a : ℝ}
    (ha : η₂ ≤ a) (ha' : a ≤ η₁ + 1) (m : ℤ) : ξ ≠ a + m := by
  have hsec : c ∈ paraSector η₁ η₂ := by
    rw [← wake_diff_M h₁ h₂ h12 h21]; exact ⟨hc, hcM⟩
  obtain ⟨⟨φ, r'⟩, ⟨hφ, hr'⟩, hφc⟩ := hsec
  obtain ⟨-, k, hk⟩ := paraRayPt_eq (by linarith [mem_Ioi.mp hr']) (by linarith)
    ((paraRay_eq_iff hr' hr).mp (hφc.trans hcr.symm))
  obtain ⟨hφ1, hφ2⟩ : η₁ < φ ∧ φ < η₂ := hφ
  intro h
  have e : φ = a + ((m + k : ℤ) : ℝ) := by push_cast; linarith
  have g1 : ((m + k : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by push_cast at e ⊢; linarith
  have g2 : ((-1 : ℤ) : ℝ) < ((m + k : ℤ) : ℝ) := by push_cast at e ⊢; linarith
  have := Int.cast_lt.1 g1
  have := Int.cast_lt.1 g2
  omega

/-! ## The landing point of the ray `1/6` -/

/-- For `s² = -1` the odd iterates of the critical value are `s - 1`, which is not fixed. -/
lemma iterate_odd_of_sq {s : ℂ} (hs : s ^ 2 = -1) (n : ℕ) :
    (fc s)^[2 * n + 1] s = s - 1 ∧ fc s (s - 1) ≠ s - 1 := by
  have e1 : fc s s = s - 1 := by rw [fc_eq]; linear_combination hs
  have e2 : fc s (s - 1) = -s := by rw [fc_eq]; linear_combination hs
  have e3 : fc s (-s) = s - 1 := by rw [fc_eq]; linear_combination hs
  refine ⟨?_, ?_⟩
  · induction n with
    | zero => simpa using e1
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, e2, e3]
  · rw [e2]
    intro h
    have : s = 1 / 2 := by linear_combination -h / 2
    rw [this] at hs
    norm_num at hs

/-- **The parameter ray `1/6` lands at `s = ±i`**, in the wake of the rays `1/7`, `2/7`. -/
theorem exists_sixth_landing (hr : 16 * r ^ 2 + 4 * r + 7 = 0)
    (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r)) (h₂ : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r)) :
    ∃ s : ℂ, (s = I ∨ s = -I) ∧ Tendsto (paraRay (1 / 6)) (𝓝[>] 1) (𝓝 s) ∧ s ∈ wake (1 / 7) (2 / 7) r := by
  obtain ⟨s, hs, hl⟩ := rayAccum_nonempty_landing (1 / 6)
  have hq : (((1 / 6 : ℚ)) : ℝ) = 1 / 6 := by norm_num
  rw [hq] at hs hl
  have hW : s ≠ r → s ∈ wake (1 / 7) (2 / 7) r := fun h =>
    mem_wake_of_tendsto h₁ h₂ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hl h
  have hI : ∀ s : ℂ, s ^ 2 = -1 → s ≠ r := by
    rintro s hs rfl
    have e : s = 9 / 4 := by linear_combination (hr - 16 * hs) / 4
    rw [e] at hs
    norm_num at hs
  rcases rayAccum_sixth_cases' hs with rfl | rfl | rfl
  · exact (not_mem_wake_of_tendsto_opposite h₁ h₂ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
      paraRay_half_lands (hW (by rintro rfl; norm_num at hr))).elim
  · exact ⟨I, Or.inl rfl, hl, hW (hI _ I_sq)⟩
  · exact ⟨-I, Or.inr rfl, hl, hW (hI _ (by rw [neg_sq, I_sq]))⟩

/-- The rays `L_n`, `R_n` do not land at `±i`: under `2n + 1` doublings they become rays that land at a fixed point. -/
lemma landing_ne_of_sq (hr : 16 * r ^ 2 + 4 * r + 7 = 0)
    (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r)) (h₂ : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r)) {s : ℂ}
    (hs : s ^ 2 = -1) (hsW : s ∈ wake (1 / 7) (2 / 7) r) (n : ℕ) :
    ¬ Tendsto (paraRay (sixthL n)) (𝓝[>] 1) (𝓝 s) ∧ ¬ Tendsto (paraRay (sixthR n)) (𝓝[>] 1) (𝓝 s) := by
  obtain ⟨N, p1, p2⟩ := pow_mul_sixth n
  obtain ⟨e, hne⟩ := iterate_odd_of_sq hs n
  constructor <;> intro hl <;> have hsM := mem_mandelbrot_of_tendsto hl <;>
    obtain ⟨⟨α, h⟩, -⟩ := sideIn_sevenths_of_mem_wake hr h₁ h₂ hsM hsW <;>
    obtain ⟨t1, t2⟩ := h.tendsto_image n
  · have hd := dynRay_lands_at_paraRay_landing (k := 2 * n + 1) (p := 3) (m := 2 + 7 * N) (by norm_num)
      (by rw [pow_add, mul_right_comm, p1]; push_cast; ring) hl t1 h.repelling₃
    rw [← e, iterate_landing hsM _ hd t1] at hne
    exact hne h.fixed
  · have hd := dynRay_lands_at_paraRay_landing (k := 2 * n + 1) (p := 3) (m := 4 + 7 * N) (by norm_num)
      (by rw [pow_add, mul_right_comm, p2]; push_cast; ring) hl t2 h.repelling₃
    rw [← e, iterate_landing hsM _ hd t2] at hne
    exact hne h.fixed

/-! ## The nest of wakes -/

/-- The parameter rays `L_n`, `R_n` land together at `x n`, and `x 0` is the root of the `1/3`-limb. -/
structure SixthNest (x : ℕ → ℂ) : Prop where
  root : 16 * x 0 ^ 2 + 4 * x 0 + 7 = 0
  land₁ : ∀ n, Tendsto (paraRay (sixthL n)) (𝓝[>] 1) (𝓝 (x n))
  land₂ : ∀ n, Tendsto (paraRay (sixthR n)) (𝓝[>] 1) (𝓝 (x n))

/-- **The parameter rays `L_n`, `R_n` land together**, for every `n`. -/
theorem sixth_paraRays_land_together (hr : 16 * r ^ 2 + 4 * r + 7 = 0)
    (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r)) (h₂ : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r)) (n : ℕ) :
    ∃ y : ℂ, Tendsto (paraRay (sixthL (n + 1))) (𝓝[>] 1) (𝓝 y) ∧
      Tendsto (paraRay (sixthR (n + 1))) (𝓝[>] 1) (𝓝 y) := by
  set L := sixthL (n + 1) with hL
  set R := sixthR (n + 1) with hR
  obtain ⟨b1, b4⟩ := sixth_succ_bounds n
  obtain ⟨-, b2, b3, -⟩ := sixth_bounds (n + 1)
  rw [← hL] at b1 b2
  rw [← hR] at b3 b4
  obtain ⟨y₁, hy₁⟩ := exists_paraRay_landing (1 / 6 - 1 / (42 * 4 ^ (n + 1)))
  obtain ⟨y₂, hy₂⟩ := exists_paraRay_landing (1 / 6 + 5 / (42 * 4 ^ (n + 1)))
  rw [show (((1 / 6 - 1 / (42 * 4 ^ (n + 1)) : ℚ)) : ℝ) = L by rw [hL, sixthL]; push_cast; ring] at hy₁
  rw [show (((1 / 6 + 5 / (42 * 4 ^ (n + 1)) : ℚ)) : ℝ) = R by rw [hR, sixthR]; push_cast; ring] at hy₂
  obtain ⟨s, hsI, hs, hsW⟩ := exists_sixth_landing hr h₁ h₂
  have hsq : s ^ 2 = -1 := by rcases hsI with rfl | rfl <;> simp
  have hy₁s : y₁ ≠ s := fun e => (landing_ne_of_sq hr h₁ h₂ hsq hsW (n + 1)).1 (e ▸ hy₁)
  have hy₂s : y₂ ≠ s := fun e => (landing_ne_of_sq hr h₁ h₂ hsq hsW (n + 1)).2 (e ▸ hy₂)
  have hsr : s ≠ r := by rintro rfl; exact wake_subset_compl hsW (Or.inl rfl)
  have hrM := mem_mandelbrot_of_tendsto h₁
  set Z := misiurewiczTail (2 * (n + 1) + 1) with hZ
  have hZf : Z.Finite := finite_misiurewiczTail _
  have hD : ∀ c ∈ wake (1 / 7) (2 / 7) r, c ∈ MandelbrotSet → c ∉ Z → SideData L R c := fun c hcW hcM hcZ => by
    obtain ⟨⟨α, h⟩, hS⟩ := sideIn_sevenths_of_mem_wake hr h₁ h₂ hcM hcW
    exact sideData_sixth hcM h hS hcZ
  -- a ray of the sector `(a, b)` is in the wake
  have hsec : ∀ {a b x}, x ∈ MandelbrotSet → a < b → b < a + 1 → ∀ φ t : ℝ, a < φ → φ < b → 1 < t →
      paraRay φ t ∈ wake a b x := fun hx hab hba φ t ha hb ht =>
    paraSector_subset_wake hab hba hx ⟨(φ, t), ⟨⟨ha, hb⟩, ht⟩, rfl⟩
  have hni : ∀ {φ θ : ℝ}, φ < θ → θ < φ + 1 → ∀ k : ℤ, φ ≠ θ + k := fun {φ θ} h h' k e => by
    have g1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith
    have g2 : (k : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 g1
    have := Int.cast_lt.1 g2
    omega
  have hni' : ∀ {φ θ : ℝ}, θ < φ → φ < θ + 1 → ∀ k : ℤ, φ ≠ θ + k := fun {φ θ} h h' k e =>
    hni h h' (-k) (by push_cast; linarith)
  suffices y₁ = y₂ from ⟨y₁, hy₁, this ▸ hy₂⟩
  by_contra hne
  by_cases e₁ : y₁ = r
  · -- the wake of the rays `L`, `2/7` contains the ray `R`
    subst e₁
    obtain ⟨tA, htA, hA⟩ := exists_paraRay_not_mem_finite ((L + 1 / 6) / 2) hZf
    obtain ⟨tB, htB, hB⟩ := exists_paraRay_not_mem_finite ((R + 2 / 7) / 2) hZf
    have hsub := wake_subset_wake_of_le h₁ h₂ hy₁ h₂ (by linarith) (by linarith) le_rfl (by norm_num)
    refine false_of_ray_in_domain (isOpen_wake hy₁ h₂) isPreconnected_wake (θ₁ := L) (θ₂ := R)
      (by linarith) (by linarith) hy₂ hs (hni' b3 (by linarith)) hy₂s
      (fun t => hsec hrM (by linarith) (by linarith) R t (by linarith) (by linarith))
      (fun t => hsec hrM (by linarith) (by linarith) (1 / 6) t (by linarith) (by norm_num))
      (mem_wake_of_tendsto hy₁ h₂ (by linarith) (by linarith) ⟨by linarith, by linarith⟩ hy₂ (Ne.symm hne))
      (mem_wake_of_tendsto hy₁ h₂ (by linarith) (by linarith) ⟨by linarith, by norm_num⟩ hs hsr) hZf ?_
      ⟨_, tA, htA, by linarith, by linarith, hsec hrM (by linarith) (by linarith) _ _ (by linarith)
        (by linarith) htA, hA, hni (by linarith) (by linarith), hni (by linarith) (by linarith)⟩
      ⟨_, tB, htB, by linarith, by linarith, hsec hrM (by linarith) (by linarith) _ _ (by linarith)
        (by linarith) htB, hB, hni' (by linarith) (by linarith), hni' (by linarith) (by linarith)⟩
      fun c hc => hD c (hsub hc)
    intro c hcΩ hcR hcM ξ t ht hct m
    constructor
    · have := angle_ne_of_mem_wake hy₁ h₂ (by linarith) (by linarith) hcΩ hcM ht hct (a := L + 1)
        (by linarith) le_rfl (m - 1)
      intro e; exact this (by push_cast; linarith)
    · rintro rfl
      exact hcR (Or.inl ⟨t, ht, by rw [← hct, paraRay_add_int _ _ ht]⟩)
  by_cases e₂ : y₂ = r
  · -- the wake of the rays `1/7`, `R` contains the ray `L`
    subst e₂
    obtain ⟨tA, htA, hA⟩ := exists_paraRay_not_mem_finite ((R + 1 / 6) / 2) hZf
    obtain ⟨tB, htB, hB⟩ := exists_paraRay_not_mem_finite ((L + 1 / 7) / 2 + ((1 : ℤ) : ℝ)) hZf
    have hsub := wake_subset_wake_of_le h₁ h₂ h₁ hy₂ (by linarith) le_rfl (by linarith) (by norm_num)
    refine false_of_ray_in_domain (isOpen_wake h₁ hy₂) isPreconnected_wake (θ₁ := L) (θ₂ := R)
      (by linarith) (by linarith) hy₁ hs (hni b2 (by linarith)) hy₁s
      (fun t => hsec hrM (by linarith) (by linarith) L t (by linarith) (by linarith))
      (fun t => hsec hrM (by linarith) (by linarith) (1 / 6) t (by norm_num) (by linarith))
      (mem_wake_of_tendsto h₁ hy₂ (by linarith) (by linarith) ⟨by linarith, by linarith⟩ hy₁ hne)
      (mem_wake_of_tendsto h₁ hy₂ (by linarith) (by linarith) ⟨by norm_num, by linarith⟩ hs hsr) hZf ?_
      ⟨_, tA, htA, by linarith, by linarith, hsec hrM (by linarith) (by linarith) _ _ (by linarith)
        (by linarith) htA, hA, hni' (by linarith) (by linarith), hni' (by linarith) (by linarith)⟩
      ⟨_, tB, htB, by push_cast; linarith, by push_cast; linarith, by
          rw [paraRay_add_int _ _ htB]
          exact hsec hrM (by linarith) (by linarith) _ _ (by linarith) (by linarith) htB, hB,
        fun k e => hni (φ := (L + 1 / 7) / 2) (θ := L) (by linarith) (by linarith) (k - 1)
          (by push_cast at e ⊢; linarith),
        fun k e => hni (φ := (L + 1 / 7) / 2) (θ := 1 / 6) (by linarith) (by linarith) (k - 1)
          (by push_cast at e ⊢; linarith)⟩
      fun c hc => hD c (hsub hc)
    intro c hcΩ hcL hcM ξ t ht hct m
    constructor
    · rintro rfl
      exact hcL (Or.inl ⟨t, ht, by rw [← hct, paraRay_add_int _ _ ht]⟩)
    · exact angle_ne_of_mem_wake h₁ hy₂ (by linarith) (by linarith) hcΩ hcM ht hct le_rfl (by linarith) m
  -- both landing points are in the wake
  have hWs := hsec hrM (a := 1 / 7) (b := 2 / 7) (by norm_num) (by norm_num)
  obtain ⟨tA, htA, hA⟩ := exists_paraRay_not_mem_finite (1 / 6) hZf
  obtain ⟨tB, htB, hB⟩ := exists_paraRay_not_mem_finite ((R + 2 / 7) / 2) hZf
  exact hne (paraRays_land_together (isOpen_wake h₁ h₂) isPreconnected_wake (by linarith) (by linarith) hy₁ hy₂
    (fun t => hWs L t (by linarith) (by linarith)) (fun t => hWs R t (by linarith) (by linarith))
    (mem_wake_of_tendsto h₁ h₂ (by norm_num) (by norm_num) ⟨by linarith, by linarith⟩ hy₁ e₁)
    (mem_wake_of_tendsto h₁ h₂ (by norm_num) (by norm_num) ⟨by linarith, by linarith⟩ hy₂ e₂) hZf
    ⟨_, tA, htA, b2, b3, hWs _ _ (by norm_num) (by norm_num) htA, hA⟩
    ⟨_, tB, htB, by linarith, by linarith, hWs _ _ (by linarith) (by linarith) htB, hB⟩
    fun c hc hcM => hD c hc.1 hcM fun h => hc.2 (Or.inr h))

/-- **E4.** The nest of wakes around the ray `1/6` exists. -/
theorem exists_sixthNest : ∃ x : ℕ → ℂ, SixthNest x := by
  obtain ⟨r, hr, h₁, h₂⟩ := sevenths_land_together
  have H : ∀ n, ∃ y : ℂ, Tendsto (paraRay (sixthL n)) (𝓝[>] 1) (𝓝 y) ∧
      Tendsto (paraRay (sixthR n)) (𝓝[>] 1) (𝓝 y) := fun n => by
    cases n with
    | zero =>
      rw [sixthL_zero, sixthR_zero]
      exact ⟨r, h₁, h₂⟩
    | succ n => exact sixth_paraRays_land_together hr h₁ h₂ n
  choose x hx₁ hx₂ using H
  refine ⟨x, ?_, hx₁, hx₂⟩
  have h0 := hx₁ 0
  rw [sixthL_zero] at h0
  rwa [tendsto_nhds_unique h0 h₁]

namespace SixthNest

variable {x : ℕ → ℂ}

lemma land₁_zero (h : SixthNest x) : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 (x 0)) := by
  have := h.land₁ 0
  rwa [sixthL_zero] at this

lemma land₂_zero (h : SixthNest x) : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 (x 0)) := by
  have := h.land₂ 0
  rwa [sixthR_zero] at this

/-- The wakes decrease. -/
theorem wake_succ_subset (h : SixthNest x) (n : ℕ) :
    wake (sixthL (n + 1)) (sixthR (n + 1)) (x (n + 1)) ⊆ wake (sixthL n) (sixthR n) (x n) := by
  obtain ⟨b1, b2, b3, b4⟩ := sixth_bounds n
  obtain ⟨-, b2', b3', -⟩ := sixth_bounds (n + 1)
  exact wake_subset_wake (h.land₁ n) (h.land₂ n) (h.land₁ _) (h.land₂ _) (by linarith) (sixthL_lt_succ n)
    (sixthR_succ_lt n) (by linarith)

lemma wake_subset_zero (h : SixthNest x) (n : ℕ) :
    wake (sixthL n) (sixthR n) (x n) ⊆ wake (1 / 7) (2 / 7) (x 0) := by
  induction n with
  | zero => rw [sixthL_zero, sixthR_zero]
  | succ n ih => exact (h.wake_succ_subset n).trans ih

/-- **The side in the wake of level `n`**, off a finite set. -/
theorem sideIn (h : SixthNest x) (n : ℕ) (hc : c ∈ MandelbrotSet)
    (hcW : c ∈ wake (sixthL n) (sixthR n) (x n)) (hcZ : c ∉ misiurewiczTail (2 * n + 1)) :
    SideIn (sixthL n) (sixthR n) (sixthL n) (sixthR n) c := by
  obtain ⟨b1, b2, b3, b4⟩ := sixth_bounds n
  refine sideIn_of_wake (h.land₁ n) (h.land₂ n) (by linarith) le_rfl le_rfl (by linarith)
    (finite_misiurewiczTail (2 * n + 1)) (fun a ha haW haZ => ?_) c hc hcW hcZ
  obtain ⟨⟨α, hα⟩, hS⟩ := sideIn_sevenths_of_mem_wake h.root h.land₁_zero h.land₂_zero ha (h.wake_subset_zero n haW)
  exact sideData_sixth ha hα hS haZ

/-- **The landing point `±i` of the ray `1/6` is in every wake.** -/
theorem exists_mem_wake (h : SixthNest x) : ∃ s : ℂ, (s = I ∨ s = -I) ∧ s ∈ MandelbrotSet ∧
    ∀ n, s ∈ wake (sixthL n) (sixthR n) (x n) := by
  obtain ⟨s, hsI, hs, hsW⟩ := exists_sixth_landing h.root h.land₁_zero h.land₂_zero
  have hsq : s ^ 2 = -1 := by rcases hsI with rfl | rfl <;> simp
  refine ⟨s, hsI, mem_mandelbrot_of_tendsto hs, fun n => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := sixth_bounds n
  refine mem_wake_of_tendsto (h.land₁ n) (h.land₂ n) (by linarith) (by linarith) ⟨b2, b3⟩ hs ?_
  intro e
  exact (landing_ne_of_sq h.root h.land₁_zero h.land₂_zero hsq hsW n).1 (e ▸ h.land₁ n)

end SixthNest

end

end MLC.Quadratic
