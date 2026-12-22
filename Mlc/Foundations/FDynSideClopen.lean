import Mlc.Foundations.FDynAngleMatch
import Mlc.Foundations.FDynMandelbrotConnected

/-!
# The two sides of a pair of landing rays are clopen in a connected set of parameters

Fix angles `θ₁ < θ₂ < θ₁ + 1` and call `A = (θ₁, θ₂)`, `B = (θ₂, θ₁ + 1)` the two intervals. A parameter `c` is
on the side `I` (`SideOn I`) if

* `c ∈ M`: the rays `θ₁, θ₂` of `f_c` land together at `w` and the critical value `c` is joined off the two rays
  and `w` to a point of the sector `I`;
* `c ∉ M`: the angle of a parameter ray through `c` lies in `I` modulo `1`.

In a preconnected set `V` of parameters off the two parameter rays, at each `c₀ ∈ V ∩ M` of which the data of
`side_locally_constant_of_ne` are available (`SideData`), the two sides cover `V`, are disjoint and open
(`side_locally_constant` inside `M`, continuity of `Φ_M` outside), hence **`V` lies on one side**
(`side_clopen`). This is the abstract part of the clopen argument in a wake; the topological part (connectedness
of the wake off the two parameter rays) and the dynamical input (`SideData`) are separate.
-/

open Complex Filter Topology Set Metric
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

lemma JoinedOff.trans {Γ : Set ℂ} {x y z : ℂ} (h₁ : JoinedOff Γ x y) (h₂ : JoinedOff Γ y z) :
    JoinedOff Γ x z := by
  have key : ∀ {a b : ℂ}, JoinedOff Γ a b → JoinedIn Γᶜ a b := by
    rintro a b ⟨q, h0, h1, hq⟩
    exact ⟨⟨q, h0, h1⟩, fun t => hq t⟩
  obtain ⟨γ, hγ⟩ := (key h₁).trans (key h₂)
  exact ⟨γ.toContinuousMap, γ.source, γ.target, fun t => hγ t⟩

/-! ## Parameters outside `M` in polar form -/

/-- The set of points `e^{2πi z}`, `a < Re z < b`, `Im z < 0`: the sector of the exterior of the disc between
the angles `a` and `b`. -/
def sector (a b : ℝ) : Set ℂ :=
  (fun z : ℂ => Complex.exp (2 * π * I * z)) '' {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < 0}

lemma isOpen_sector (a b : ℝ) : IsOpen (sector a b) := by
  have h1 : IsOpen {z : ℂ | a < z.re ∧ z.re < b ∧ z.im < 0} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  have h2 : (fun z : ℂ => Complex.exp (2 * π * I * z)) =
      Complex.exp ∘ (fun z : ℂ => (2 * π * I) * z) := rfl
  unfold sector
  rw [h2, Set.image_comp]
  have hm : IsOpenMap (fun z : ℂ => (2 * π * I) * z) :=
    (Homeomorph.mulLeft₀ (2 * π * I : ℂ) (by simp [Real.pi_ne_zero])).isOpenMap
  exact Complex.isOpenMap_exp _ (hm _ h1)

/-- The parameter `c ∉ M` has a parameter ray of angle in `(a, b)` modulo `1` through it. -/
def SideOut (a b : ℝ) (c : ℂ) : Prop := ∃ ξ r : ℝ, 1 < r ∧ paraRay ξ r = c ∧ AngleIn a b ξ

lemma exists_paraRay_of_not_mem {c : ℂ} (hc : c ∉ MandelbrotSet) :
    ∃ ξ r : ℝ, 1 < r ∧ paraRay ξ r = c := by
  have hw := one_lt_norm_phiMExt hc
  refine ⟨Complex.arg (PhiMExt c) / (2 * π), ‖PhiMExt c‖, hw, ?_⟩
  have h : paraRayPt (Complex.arg (PhiMExt c) / (2 * π)) ‖PhiMExt c‖ = PhiMExt c := by
    unfold paraRayPt
    have h2 : (((2 * π * (Complex.arg (PhiMExt c) / (2 * π)) : ℝ)) : ℂ) =
        (Complex.arg (PhiMExt c) : ℂ) := by
      push_cast; field_simp
    rw [h2]
    exact Complex.norm_mul_exp_arg_mul_I _
  unfold paraRay
  rw [h]
  exact psiM_phiMExt hc

lemma exp_two_pi_I_mul (z : ℂ) :
    Complex.exp (2 * π * I * z) = paraRayPt z.re (Real.exp (-2 * π * z.im)) := by
  unfold paraRayPt
  have e : 2 * (π : ℂ) * I * z = ((-2 * π * z.im : ℝ) : ℂ) + ((2 * π * z.re : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [e, Complex.exp_add, ← Complex.ofReal_exp]

lemma paraRayPt_add_int (ξ r : ℝ) (k : ℤ) : paraRayPt (ξ + k) r = paraRayPt ξ r := by
  unfold paraRayPt
  have e : (((2 * π * (ξ + k) : ℝ)) : ℂ) * I =
      ((2 * π * ξ : ℝ) : ℂ) * I + (k : ℂ) * (2 * π * I) := by push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma sideOut_iff {a b : ℝ} {c : ℂ} (hc : c ∉ MandelbrotSet) :
    SideOut a b c ↔ PhiMExt c ∈ sector a b := by
  constructor
  · rintro ⟨ξ, r, hr, hcr, k, hk1, hk2⟩
    have hΦ : PhiMExt c = paraRayPt ξ r := by rw [← hcr]; exact phiMExt_paraRay hr
    have hlog := Real.log_pos hr
    refine ⟨⟨ξ + k, -Real.log r / (2 * π)⟩, ⟨hk1, hk2, ?_⟩, ?_⟩
    · show -Real.log r / (2 * π) < 0
      have : 0 < Real.log r / (2 * π) := by positivity
      rw [neg_div]; linarith
    · show Complex.exp (2 * π * I * _) = _
      rw [exp_two_pi_I_mul, hΦ, ← paraRayPt_add_int ξ r k]
      congr 2
      show Real.exp (-2 * π * (-Real.log r / (2 * π))) = r
      have : -2 * π * (-Real.log r / (2 * π)) = Real.log r := by
        field_simp
      rw [this, Real.exp_log (by linarith)]
  · rintro ⟨z, ⟨h1, h2, h3⟩, hz⟩
    have hr : 1 < Real.exp (-2 * π * z.im) :=
      Real.one_lt_exp_iff.2 (by nlinarith [Real.pi_pos])
    have hpt : paraRayPt z.re (Real.exp (-2 * π * z.im)) = PhiMExt c := by
      rw [← hz]; exact (exp_two_pi_I_mul z).symm
    refine ⟨z.re, Real.exp (-2 * π * z.im), hr, ?_, 0, by simpa using h1, by simpa using h2⟩
    unfold paraRay
    rw [hpt]
    exact psiM_phiMExt hc

/-! ## The sides -/

/-- For `c ∈ M`: the rays `θ₁, θ₂` of `f_c` land together at `w`, and the critical value `c` is joined off the two
rays and `w` to a point of the sector `(a, b)`. -/
def SideIn (θ₁ θ₂ a b : ℝ) (c : ℂ) : Prop :=
  ∃ (w : ℂ) (φ s₀ : ℝ), Tendsto (fun s : ℝ => dynRay c θ₁ s) (𝓝[>] 1) (𝓝 w) ∧
    Tendsto (fun s : ℝ => dynRay c θ₂ s) (𝓝[>] 1) (𝓝 w) ∧ 0 < s₀ ∧ a < φ ∧ φ < b ∧
    JoinedOff (rayGraph (psiU c) θ₁ θ₂ w) c (extRay (psiU c) φ s₀)

/-- The parameter `c` is on the side `(a, b)` of the pair of angles `θ₁, θ₂`. -/
def SideOn (θ₁ θ₂ a b : ℝ) (c : ℂ) : Prop :=
  (c ∈ MandelbrotSet ∧ SideIn θ₁ θ₂ a b c) ∨ (c ∉ MandelbrotSet ∧ SideOut a b c)

/-- The data of `side_locally_constant_of_ne` at the parameter `c₀`. -/
def SideData (θ₁ θ₂ : ℝ) (c₀ : ℂ) : Prop :=
  ∃ (z₀ w₀ : ℂ) (k p : ℕ) (m₁ m₂ : ℤ), 1 ≤ p ∧ (2 : ℝ) ^ p * (2 ^ k * θ₁) = 2 ^ k * θ₁ + m₁ ∧
    (2 : ℝ) ^ p * (2 ^ k * θ₂) = 2 ^ k * θ₂ + m₂ ∧
    Tendsto (fun s : ℝ => dynRay c₀ (2 ^ k * θ₁) s) (𝓝[>] 1) (𝓝 z₀) ∧
    Tendsto (fun s : ℝ => dynRay c₀ (2 ^ k * θ₂) s) (𝓝[>] 1) (𝓝 z₀) ∧
    1 < ‖deriv ((fc c₀)^[p]) z₀‖ ∧
    Tendsto (fun s : ℝ => dynRay c₀ θ₁ s) (𝓝[>] 1) (𝓝 w₀) ∧
    Tendsto (fun s : ℝ => dynRay c₀ θ₂ s) (𝓝[>] 1) (𝓝 w₀) ∧
    deriv ((fc c₀)^[k]) w₀ ≠ 0 ∧ c₀ ≠ w₀

/-- A parameter of `M` with `SideData` is on one of the two sides. -/
lemma sideOn_cover_of_mem {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) {c₀ : ℂ}
    (hc₀ : c₀ ∈ MandelbrotSet) (hD : SideData θ₁ θ₂ c₀) :
    SideOn θ₁ θ₂ θ₁ θ₂ c₀ ∨ SideOn θ₁ θ₂ θ₂ (θ₁ + 1) c₀ := by
  obtain ⟨z₀, w₀, k, p, m₁, m₂, hp, hm1, hm2, hz1, hz2, hrep, hw1, hw2, hd, hne⟩ := hD
  obtain ⟨φ, s₀, hs₀, hφ, δ, hδ, H⟩ :=
    side_locally_constant_of_ne hc₀ hp hm1 hm2 hz1 hz2 hrep hw1 hw2 hd h12 h21 hne
  obtain ⟨w, T1, T2, J⟩ := (H c₀ (by simpa using hδ)).1 hc₀
  rcases hφ with hφ | hφ
  · exact Or.inl (Or.inl ⟨hc₀, w, φ, s₀, T1, T2, hs₀, hφ.1, hφ.2, J⟩)
  · exact Or.inr (Or.inl ⟨hc₀, w, φ, s₀, T1, T2, hs₀, hφ.1, hφ.2, J⟩)

/-- A parameter outside `M` off the two parameter rays is on one of the two sides. -/
lemma sideOn_cover_of_not_mem {θ₁ θ₂ : ℝ} (_h12 : θ₁ < θ₂) (_h21 : θ₂ < θ₁ + 1) {c : ℂ}
    (hc : c ∉ MandelbrotSet)
    (hoff : ∀ ξ r : ℝ, 1 < r → paraRay ξ r = c → ∀ m : ℤ, ξ ≠ θ₁ + m ∧ ξ ≠ θ₂ + m) :
    SideOn θ₁ θ₂ θ₁ θ₂ c ∨ SideOn θ₁ θ₂ θ₂ (θ₁ + 1) c := by
  obtain ⟨ξ, r, hr, hcr⟩ := exists_paraRay_of_not_mem hc
  set k : ℤ := -⌊ξ - θ₁⌋ with hk
  have hfl1 := Int.floor_le (ξ - θ₁)
  have hfl2 := Int.lt_floor_add_one (ξ - θ₁)
  have hξk1 : θ₁ ≤ ξ + k := by rw [hk]; push_cast; linarith
  have hξk2 : ξ + k < θ₁ + 1 := by rw [hk]; push_cast; linarith
  have hne := hoff ξ r hr hcr
  have hne1 : θ₁ ≠ ξ + k := fun h => (hne (-k)).1 (by rw [h]; push_cast; ring)
  have hne2 : θ₂ ≠ ξ + k := fun h => (hne (-k)).2 (by rw [h]; push_cast; ring)
  rcases lt_trichotomy (ξ + k) θ₂ with h | h | h
  · exact Or.inl (Or.inr ⟨hc, ξ, r, hr, hcr, k, lt_of_le_of_ne hξk1 hne1, h⟩)
  · exact absurd h.symm hne2
  · exact Or.inr (Or.inr ⟨hc, ξ, r, hr, hcr, k, h, hξk2⟩)

/-- The side of a parameter of `M` with `SideData` is stable. -/
lemma sideOn_eventually_of_mem {θ₁ θ₂ a b : ℝ} (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1)
    (hab : (a = θ₁ ∧ b = θ₂) ∨ (a = θ₂ ∧ b = θ₁ + 1)) {c₀ : ℂ} (hc₀ : c₀ ∈ MandelbrotSet)
    (hD : SideData θ₁ θ₂ c₀) (hS : SideOn θ₁ θ₂ a b c₀) : ∀ᶠ c in 𝓝 c₀, SideOn θ₁ θ₂ a b c := by
  obtain ⟨z₀, w₀, k, p, m₁, m₂, hp, hm1, hm2, hz1, hz2, hrep, hw1, hw2, hd, hne⟩ := hD
  obtain ⟨w, φ, s₀, T1, T2, hs₀, ha, hb, J⟩ := hS.resolve_right (fun h => h.1 hc₀) |>.2
  obtain rfl := tendsto_nhds_unique T1 hw1
  obtain ⟨δ, hδ, H⟩ := side_locally_constant hc₀ hp hm1 hm2 hz1 hz2 hrep hw1 hw2 hd h12 h21 hs₀ J
  filter_upwards [Metric.ball_mem_nhds c₀ hδ] with c hc
  have hc' : ‖c - c₀‖ < δ := by simpa [dist_eq_norm] using hc
  by_cases hcM : c ∈ MandelbrotSet
  · obtain ⟨w', T1', T2', J'⟩ := (H c hc').1 hcM
    exact Or.inl ⟨hcM, w', φ, s₀, T1', T2', hs₀, ha, hb, J'⟩
  · obtain ⟨ξ, r, hr, hcr⟩ := exists_paraRay_of_not_mem hcM
    have hA := (H c hc').2 hcM ξ r hr hcr
    refine Or.inr ⟨hcM, ξ, r, hr, hcr, ?_⟩
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hA.1 ⟨ha, hb⟩
    · exact hA.2 ⟨ha, hb⟩

/-- The side of a parameter outside `M` is stable. -/
lemma sideOn_eventually_of_not_mem {θ₁ θ₂ a b : ℝ} {c₀ : ℂ} (hc₀ : c₀ ∉ MandelbrotSet)
    (hS : SideOn θ₁ θ₂ a b c₀) : ∀ᶠ c in 𝓝 c₀, SideOn θ₁ θ₂ a b c := by
  have hout : SideOut a b c₀ := (hS.resolve_left (fun h => hc₀ h.1)).2
  have hmem := (sideOut_iff hc₀).1 hout
  have hopen : MandelbrotSetᶜ ∈ 𝓝 c₀ := isClosed_mandelbrot.isOpen_compl.mem_nhds hc₀
  have hcont : ContinuousAt PhiMExt c₀ := phiMExt_differentiableOn.continuousOn.continuousAt hopen
  filter_upwards [hopen, hcont.eventually_mem ((isOpen_sector a b).mem_nhds hmem)] with c hc hc2
  exact Or.inr ⟨hc, (sideOut_iff hc).2 hc2⟩

/-- The two sides are disjoint. -/
lemma sideOn_disjoint {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) {c : ℂ}
    (hA : SideOn θ₁ θ₂ θ₁ θ₂ c) (hB : SideOn θ₁ θ₂ θ₂ (θ₁ + 1) c) : False := by
  rcases hA with ⟨hcM, w, φ, s, T1, T2, hs, ha, hb, J⟩ | ⟨hcM, ξ, r, hr, hcr, k, hk1, hk2⟩
  · obtain ⟨w', φ', s', T1', T2', hs', ha', hb', J'⟩ := (hB.resolve_right (fun h => h.1 hcM)).2
    obtain rfl := tendsto_nhds_unique T1 T1'
    have hψ := isInvBottcher_psiU hcM
    exact hψ.noPathAvoiding_rayGraph h12 h21 (tendsto_extRay_of_dynRay T1)
      (tendsto_extRay_of_dynRay T2) ⟨ha, hb⟩ ⟨ha', hb'⟩ hs hs' (J.symm.trans J')
  · obtain ⟨ξ', r', hr', hcr', k', hk1', hk2'⟩ := (hB.resolve_left (fun h => hcM h.1)).2
    have hpt : paraRayPt ξ r = paraRayPt ξ' r' := (paraRay_eq_iff hr hr').1 (hcr.trans hcr'.symm)
    have hrr : r = r' := by
      have := congrArg norm hpt
      rwa [norm_paraRayPt ξ (by linarith), norm_paraRayPt ξ' (by linarith)] at this
    subst hrr
    have hexp : Complex.exp (((2 * π * ξ : ℝ) : ℂ) * I) = Complex.exp (((2 * π * ξ' : ℝ) : ℂ) * I) := by
      unfold paraRayPt at hpt
      exact mul_left_cancel₀ (by exact_mod_cast (by linarith : r ≠ 0)) hpt
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
    have him := congrArg Complex.im hn
    simp at him
    have hξ : ξ = ξ' + n := by
      have hπ : 0 < π := Real.pi_pos
      have : 2 * π * ξ = 2 * π * ξ' + n * (2 * π) := by linarith
      nlinarith [this]
    -- the two representatives of the angle differ by an integer
    have h1 : ((k' : ℤ) - n - k : ℝ) < 1 := by
      have : ξ' + k' = ξ + (k' - n) := by rw [hξ]; ring
      linarith
    have h2 : (0 : ℝ) < (k' : ℤ) - n - k := by
      have : ξ' + k' = ξ + (k' - n) := by rw [hξ]; ring
      linarith
    have h1' : ((k' - n - k : ℤ) : ℝ) < 1 := by push_cast; exact h1
    have h2' : (0 : ℝ) < ((k' - n - k : ℤ) : ℝ) := by push_cast; exact h2
    have := Int.cast_lt.1 (by simpa using h1' : ((k' - n - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ))
    have := Int.cast_lt.1 (by simpa using h2' : ((0 : ℤ) : ℝ) < ((k' - n - k : ℤ) : ℝ))
    omega

/-- **The two sides are clopen in a preconnected set of parameters.** Let `V` be a preconnected set of
parameters containing no point on the parameter rays `θ₁, θ₂` outside `M`, such that every `c₀ ∈ V ∩ M` carries
the data of `side_locally_constant_of_ne` (`SideData`). Then `V` lies on one side of the pair of rays. -/
theorem side_clopen {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) {V : Set ℂ}
    (hV : IsPreconnected V) (hD : ∀ c ∈ V, c ∈ MandelbrotSet → SideData θ₁ θ₂ c)
    (hoff : ∀ c ∈ V, c ∉ MandelbrotSet →
      ∀ ξ r : ℝ, 1 < r → paraRay ξ r = c → ∀ m : ℤ, ξ ≠ θ₁ + m ∧ ξ ≠ θ₂ + m) :
    (∀ c ∈ V, SideOn θ₁ θ₂ θ₁ θ₂ c) ∨ (∀ c ∈ V, SideOn θ₁ θ₂ θ₂ (θ₁ + 1) c) := by
  have hev : ∀ {a b : ℝ}, ((a = θ₁ ∧ b = θ₂) ∨ (a = θ₂ ∧ b = θ₁ + 1)) → ∀ c ∈ V,
      SideOn θ₁ θ₂ a b c → ∀ᶠ c' in 𝓝 c, SideOn θ₁ θ₂ a b c' := by
    intro a b hab c hcV hS
    by_cases hcM : c ∈ MandelbrotSet
    · exact sideOn_eventually_of_mem h12 h21 hab hcM (hD c hcV hcM) hS
    · exact sideOn_eventually_of_not_mem hcM hS
  have hcov : ∀ c ∈ V, SideOn θ₁ θ₂ θ₁ θ₂ c ∨ SideOn θ₁ θ₂ θ₂ (θ₁ + 1) c := by
    intro c hcV
    by_cases hcM : c ∈ MandelbrotSet
    · exact sideOn_cover_of_mem h12 h21 hcM (hD c hcV hcM)
    · exact sideOn_cover_of_not_mem h12 h21 hcM (hoff c hcV hcM)
  have hdisj : Disjoint (interior {c | SideOn θ₁ θ₂ θ₁ θ₂ c})
      (interior {c | SideOn θ₁ θ₂ θ₂ (θ₁ + 1) c}) := by
    rw [Set.disjoint_left]
    intro c hA hB
    exact sideOn_disjoint h12 h21 (interior_subset hA) (interior_subset hB)
  have hsub : V ⊆ interior {c | SideOn θ₁ θ₂ θ₁ θ₂ c} ∪ interior {c | SideOn θ₁ θ₂ θ₂ (θ₁ + 1) c} := by
    intro c hcV
    rcases hcov c hcV with h | h
    · exact Or.inl (mem_interior_iff_mem_nhds.2 (hev (Or.inl ⟨rfl, rfl⟩) c hcV h))
    · exact Or.inr (mem_interior_iff_mem_nhds.2 (hev (Or.inr ⟨rfl, rfl⟩) c hcV h))
  rcases hV.subset_or_subset isOpen_interior isOpen_interior hdisj hsub with h | h
  · exact Or.inl fun c hc => interior_subset (h hc)
  · exact Or.inr fun c hc => interior_subset (h hc)

end

end MLC.Quadratic
