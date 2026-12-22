import Mlc.Research.WakeInduction
import Mlc.Foundations.FDynWakeClopen
import Mlc.Foundations.FDynPreperiodicLanding

/-!
# The parameter rays `θ_n`, `1 - θ_n` land together, for every `n ≥ 2`

Put `θ_n = 1/2 - 1/(3 · 2^n)` (`thetaN`) and `Z_n = misiurewiczTail n` (finite, increasing in `n`). By induction on
`n ≥ 2` (`exists_tipWake`):

* the parameter rays `θ_n`, `1 - θ_n` land at one point `x_n`, which is real;
* the wake `W_n = wake θ_n (1 - θ_n) x_n` lies in `W_2`, and `W_{n+1} ⊆ W_n`;
* every `c ∈ M ∩ W_n` off `Z_n` is on the side `(θ_n, 1 - θ_n)` of the pair of dynamical rays `θ_n`, `1 - θ_n`.

Base: `x_2` is `five_twelfths_lands_real`. On `W_2` the pair `1/3`, `2/3` lands at a repelling fixed point, which
gives the side of `c` in this pair (`sideIn_of_wake`, with preperiod `0`), hence the data of the pair `θ_2`.
Step: `W_n` minus the finite set `Z_{n+1} ⊇ Z_n` carries the data of the pair `θ_{n+1}` (`sideData_of_sideIn`), the
rays `θ_{n+1}`, `1 - θ_{n+1}` do not land at `x_n` (`landing_succ_ne`: the images of `θ_n`, `θ_{n+1}` under `n`
doublings land at `z` and `-z`), so they land in `W_n` and land together (`paraRays_land_together`).
The exceptional parameters `Z_n` are removed at every level and never crossed.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

lemma thetaN_one : thetaN 1 = 1 / 3 := by unfold thetaN; norm_num

lemma thetaN_two : thetaN 2 = 5 / 12 := by unfold thetaN; norm_num

lemma thetaN_lt_succ (n : ℕ) : thetaN n < thetaN (n + 1) := by
  have h : (0 : ℝ) < 1 / (3 * 2 ^ n) := by positivity
  have e : 1 / (3 * (2 : ℝ) ^ (n + 1)) = 1 / (3 * 2 ^ n) / 2 := by rw [pow_succ]; field_simp
  unfold thetaN
  rw [e]; linarith

lemma misiurewiczTail_mono {m n : ℕ} (h : m ≤ n) : misiurewiczTail m ⊆ misiurewiczTail n :=
  fun _ ⟨k, hk, hc⟩ => ⟨k, hk.trans h, hc⟩

/-- A finite set misses a point of every parameter ray. -/
lemma exists_paraRay_not_mem_finite (φ : ℝ) {S : Set ℂ} (hS : S.Finite) :
    ∃ r : ℝ, 1 < r ∧ paraRay φ r ∉ S := by
  by_contra h
  push Not at h
  have hinj : InjOn (paraRay φ) (Ioi (1 : ℝ)) := fun r hr r' hr' e =>
    (paraRayPt_eq (by linarith [mem_Ioi.mp hr]) (by linarith [mem_Ioi.mp hr'])
      ((paraRay_eq_iff hr hr').mp e)).1
  exact (Ioi_infinite (1 : ℝ)) (Set.Finite.of_finite_image
    (hS.subset (by rintro _ ⟨r, hr, rfl⟩; exact h r hr)) hinj)

/-- **The side in a wake.** Let `W` be the wake of the parameter rays `η₁ < η₂`, with `a ≤ η₁`, `η₂ ≤ b < a + 1`, and
let the parameters of `M ∩ W` off a finite set `S` carry the data of the pair `a, b`. Then they are on the side
`(a, b)` of the pair. -/
theorem sideIn_of_wake {a b η₁ η₂ : ℝ} {x : ℂ} (h₁ : Tendsto (paraRay η₁) (𝓝[>] 1) (𝓝 x))
    (h₂ : Tendsto (paraRay η₂) (𝓝[>] 1) (𝓝 x)) (h12 : η₁ < η₂) (ha : a ≤ η₁) (hb : η₂ ≤ b)
    (hba : b < a + 1) {S : Set ℂ} (hS : S.Finite)
    (hD : ∀ c ∈ MandelbrotSet, c ∈ wake η₁ η₂ x → c ∉ S → SideData a b c) :
    ∀ c ∈ MandelbrotSet, c ∈ wake η₁ η₂ x → c ∉ S → SideIn a b a b c := by
  have h21 : η₂ < η₁ + 1 := by linarith
  have hab : a < b := by linarith
  have hx := mem_mandelbrot_of_tendsto h₁
  have hV : IsPreconnected (wake η₁ η₂ x \ S) :=
    IsPreconnected.diff_finite_of_isOpen (isOpen_wake h₁ h₂) isPreconnected_wake hS
  have hoff : ∀ c ∈ wake η₁ η₂ x \ S, c ∉ MandelbrotSet →
      ∀ ξ r : ℝ, 1 < r → paraRay ξ r = c → ∀ m : ℤ, ξ ≠ a + m ∧ ξ ≠ b + m := by
    intro c hc hcM ξ r hr hcr m
    have hsec : c ∈ paraSector η₁ η₂ := by
      rw [← wake_diff_M h₁ h₂ h12 h21]; exact ⟨hc.1, hcM⟩
    obtain ⟨⟨φ, r'⟩, ⟨hφ, hr'⟩, hφc⟩ := hsec
    obtain ⟨-, k, hk⟩ := paraRayPt_eq (by linarith [mem_Ioi.mp hr']) (by linarith)
      ((paraRay_eq_iff hr' hr).mp (hφc.trans hcr.symm))
    have hn := not_exists_int_add_eq_of_lt (a := a) (b := b) hba
      ⟨lt_of_le_of_lt ha hφ.1, lt_of_lt_of_le hφ.2 hb⟩
    constructor
    · intro h
      refine hn.1 (m + k) ?_
      push_cast; linarith
    · intro h
      refine hn.2 (m + k) ?_
      push_cast; linarith
  obtain ⟨r, hr, hrS⟩ := exists_paraRay_not_mem_finite ((η₁ + η₂) / 2) hS
  have hrW : paraRay ((η₁ + η₂) / 2) r ∈ wake η₁ η₂ x :=
    paraSector_subset_wake h12 h21 hx ⟨((η₁ + η₂) / 2, r), ⟨⟨by linarith, by linarith⟩, hr⟩, rfl⟩
  have hside : SideOn a b a b (paraRay ((η₁ + η₂) / 2) r) :=
    Or.inr ⟨paraRay_mem hr, _, r, hr, rfl, 0, by push_cast; linarith, by push_cast; linarith⟩
  intro c hcM hcW hcS
  rcases side_clopen hab hba hV (fun c hc hcM => hD c hcM hc.1 hc.2) hoff with h | h
  · exact ((h c ⟨hcW, hcS⟩).resolve_right fun h' => h'.1 hcM).2
  · exact (sideOn_disjoint hab hba hside (h _ ⟨hrW, hrS⟩)).elim

/-- **Nested wakes.** If `a < η₁ < η₂ < b < a + 1`, the wake of the rays `η₁, η₂` lies in the wake of `a, b`. -/
theorem wake_subset_wake {a b η₁ η₂ : ℝ} {x y : ℂ} (ha₁ : Tendsto (paraRay a) (𝓝[>] 1) (𝓝 x))
    (hb₁ : Tendsto (paraRay b) (𝓝[>] 1) (𝓝 x)) (h₁ : Tendsto (paraRay η₁) (𝓝[>] 1) (𝓝 y))
    (h₂ : Tendsto (paraRay η₂) (𝓝[>] 1) (𝓝 y)) (h12 : η₁ < η₂) (ha : a < η₁) (hb : η₂ < b)
    (hba : b < a + 1) : wake η₁ η₂ y ⊆ wake a b x := by
  have h21 : η₂ < η₁ + 1 := by linarith
  have hx := mem_mandelbrot_of_tendsto ha₁
  have hy := mem_mandelbrot_of_tendsto h₁
  have hmid : paraRay ((η₁ + η₂) / 2) 2 ∈ wake a b x :=
    paraSector_subset_wake (by linarith) hba hx
      ⟨((η₁ + η₂) / 2, 2), ⟨⟨by linarith, by linarith⟩, by norm_num⟩, rfl⟩
  have hsub : wake η₁ η₂ y ⊆ (paraRayGraph a b x)ᶜ := by
    rintro w hw (rfl | ⟨r, hr, rfl | rfl⟩)
    · exact not_mem_wake_of_tendsto_opposite h₁ h₂ h12 h21 ⟨by linarith, by linarith⟩ hb₁ hw
    · have := wake_disjoint_opposite h₁ h₂ h12 h21 (φ := a + 1) ⟨by linarith, by linarith⟩ hr
      refine this ?_
      have e := paraRay_add_int a 1 hr
      push_cast at e
      rwa [e]
    · exact wake_disjoint_opposite h₁ h₂ h12 h21 (φ := b) ⟨by linarith, by linarith⟩ hr hw
  have h := isPreconnected_wake.subset_connectedComponentIn (midpoint_mem_wake h12 h21 hy) hsub
  rwa [← connectedComponentIn_eq hmid] at h

/-- The dynamical data of the rays `1/3`, `2/3`: they land together at the repelling fixed point `z`. -/
def ThirdsAt (c z : ℂ) : Prop :=
  Tendsto (fun s : ℝ => dynRay c (1 / 3) s) (𝓝[>] 1) (𝓝 z) ∧
    Tendsto (fun s : ℝ => dynRay c (2 / 3) s) (𝓝[>] 1) (𝓝 z) ∧ fc c z = z ∧ 1 < ‖deriv ((fc c)^[2]) z‖

lemma tendsto_dynRay_add_int {c z : ℂ} {θ θ' : ℝ} (k : ℤ) (h : θ' = θ + k)
    (hz : Tendsto (fun s : ℝ => dynRay c θ s) (𝓝[>] 1) (𝓝 z)) :
    Tendsto (fun s : ℝ => dynRay c θ' s) (𝓝[>] 1) (𝓝 z) := by
  subst h
  refine hz.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (dynRay_add_int c _ _ (by linarith [show (1 : ℝ) < s from hs])).symm

/-- The image of the ray `θ_{m+1}` under `m + 1` doublings lands at `z`. -/
lemma tendsto_dynRay_image_thetaN {c z : ℂ} (h : ThirdsAt c z) (m : ℕ) :
    Tendsto (fun s : ℝ => dynRay c (2 ^ (m + 1) * thetaN (m + 1)) s) (𝓝[>] 1) (𝓝 z) := by
  refine tendsto_dynRay_add_int (2 ^ m - 1) ?_ h.2.1
  unfold thetaN; push_cast; field_simp; ring

/-- If the parameter ray `θ_{m+1}` lands at `x`, the ray `θ_{m+1}` of `f_x` lands at the critical value `x`. -/
lemma dynRay_thetaN_lands {x z : ℂ} (h : ThirdsAt x z) (m : ℕ)
    (hl : Tendsto (paraRay (thetaN (m + 1))) (𝓝[>] 1) (𝓝 x)) :
    Tendsto (fun s : ℝ => dynRay x (thetaN (m + 1)) s) (𝓝[>] 1) (𝓝 x) := by
  refine dynRay_lands_at_paraRay_landing (k := m + 1) (p := 2) (m := 3 * 2 ^ m - 1) (by norm_num) ?_ hl
    (tendsto_dynRay_image_thetaN h m) h.2.2.2
  unfold thetaN; push_cast; field_simp; ring

/-- **The rays `θ_n` and `θ_{n+1}` do not land at the same parameter**: under `n` doublings the dynamical rays
land at `z` and `-z`, and the repelling point `z` is not `0`. -/
theorem landing_succ_ne {x z : ℂ} (h : ThirdsAt x z) (m : ℕ)
    (h₁ : Tendsto (paraRay (thetaN (m + 1))) (𝓝[>] 1) (𝓝 x))
    (h₂ : Tendsto (paraRay (thetaN (m + 2))) (𝓝[>] 1) (𝓝 x)) : False := by
  have hx := mem_mandelbrot_of_tendsto h₁
  have e₁ := iterate_landing hx (m + 1) (dynRay_thetaN_lands h m h₁) (tendsto_dynRay_image_thetaN h m)
  have hneg : Tendsto (fun s : ℝ => dynRay x (1 / 3 + 1 / 2) s) (𝓝[>] 1) (𝓝 (-z)) :=
    tendsto_dynRay_of_extRay
      ((isInvBottcher_psiU hx).tendsto_extRay_add_half hx (tendsto_extRay_of_dynRay h.1))
  have hneg' : Tendsto (fun s : ℝ => dynRay x (2 ^ (m + 1) * thetaN (m + 2)) s) (𝓝[>] 1) (𝓝 (-z)) := by
    refine tendsto_dynRay_add_int (2 ^ m - 1) ?_ hneg
    unfold thetaN; push_cast; field_simp; ring
  have e₂ := iterate_landing hx (m + 1) (dynRay_thetaN_lands h (m + 1) h₂) hneg'
  have hz : z = 0 := self_eq_neg.1 (e₁.symm.trans e₂)
  have hrep := h.2.2.2
  have hd : deriv ((fc x)^[2]) z = 0 :=
    (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff x z 2).2 ⟨0, by norm_num, by simpa using hz⟩
  rw [hd] at hrep
  norm_num at hrep

/-! ## The induction -/

/-- The statement of level `n`, relative to a fixed ambient wake `W'`. -/
structure TipWake (W' : Set ℂ) (n : ℕ) (x : ℂ) : Prop where
  land₁ : Tendsto (paraRay (thetaN n)) (𝓝[>] 1) (𝓝 x)
  land₂ : Tendsto (paraRay (1 - thetaN n)) (𝓝[>] 1) (𝓝 x)
  sub : wake (thetaN n) (1 - thetaN n) x ⊆ W'
  side : ∀ c ∈ MandelbrotSet, c ∈ wake (thetaN n) (1 - thetaN n) x → c ∉ misiurewiczTail n →
    SideIn (thetaN n) (1 - thetaN n) (thetaN n) (1 - thetaN n) c

namespace TipWake

variable {W' : Set ℂ} {n : ℕ} {x : ℂ}

/-- The landing point is real. -/
lemma conj_eq (h : TipWake W' n x) : conj x = x :=
  tendsto_nhds_unique (paraRay_one_sub_tendsto h.land₁) h.land₂

lemma mem_closure (h : TipWake W' n x) (hn : 2 ≤ n) : x ∈ closure (wake (thetaN n) (1 - thetaN n) x) := by
  obtain ⟨h1, h2⟩ := thetaN_bounds hn
  have hx := mem_mandelbrot_of_tendsto h.land₁
  -- the ray `θ_n` is in the closure of the sector, by continuity in the angle
  refine closure_mono (paraSector_subset_wake (by linarith) (by linarith) hx) ?_
  refine isClosed_closure.mem_of_tendsto h.land₁ ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hc : ContinuousAt (fun p : ℝ × ℝ => paraRay p.1 p.2) (thetaN n, r) :=
    continuousOn_paraRay_joint.continuousAt
      ((isOpen_lt continuous_const continuous_snd).mem_nhds (show (1 : ℝ) < r from hr))
  have hc' : Tendsto (fun φ : ℝ => paraRay φ r) (𝓝[>] thetaN n) (𝓝 (paraRay (thetaN n) r)) :=
    (hc.tendsto.comp ((continuous_id.prodMk continuous_const).tendsto (thetaN n))).mono_left
      nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc' ?_
  filter_upwards [Ioo_mem_nhdsGT (show thetaN n < 1 - thetaN n by linarith)] with φ hφ
  exact ⟨(φ, r), ⟨hφ, hr⟩, rfl⟩

/-- **The inductive step.** -/
theorem succ (h : TipWake W' n x) (hn : 2 ≤ n)
    (hW' : ∀ c ∈ MandelbrotSet, c ∈ closure W' → ∃ z, ThirdsAt c z) :
    ∃ y, TipWake W' (n + 1) y ∧
      wake (thetaN (n + 1)) (1 - thetaN (n + 1)) y ⊆ wake (thetaN n) (1 - thetaN n) x := by
  obtain ⟨h1, h2⟩ := thetaN_bounds hn
  obtain ⟨h1', h2'⟩ := thetaN_bounds (show 2 ≤ n + 1 by omega)
  have hlt := thetaN_lt_succ n
  have hxM := mem_mandelbrot_of_tendsto h.land₁
  have hWo := isOpen_wake h.land₁ h.land₂
  have hsec : ∀ φ r : ℝ, thetaN n < φ → φ < 1 - thetaN n → 1 < r →
      paraRay φ r ∈ wake (thetaN n) (1 - thetaN n) x := fun φ r ha hb hr =>
    paraSector_subset_wake (by linarith) (by linarith) hxM ⟨(φ, r), ⟨⟨ha, hb⟩, hr⟩, rfl⟩
  -- the landing point of `θ_{n+1}` and its mirror image
  obtain ⟨y, hy⟩ := exists_paraRay_landing (1 / 2 - 1 / (3 * 2 ^ (n + 1)))
  have hq : (((1 / 2 - 1 / (3 * 2 ^ (n + 1)) : ℚ)) : ℝ) = thetaN (n + 1) := by
    unfold thetaN; push_cast; ring
  rw [hq] at hy
  have hy' := paraRay_one_sub_tendsto hy
  obtain ⟨z, hz⟩ := hW' x hxM (closure_mono h.sub (h.mem_closure hn))
  have hyx : y ≠ x := by
    rintro rfl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact landing_succ_ne hz m h.land₁ hy
  have hyx' : conj y ≠ x := fun e => hyx (by
    have := congrArg conj e
    rwa [Complex.conj_conj, h.conj_eq] at this)
  have hyW := mem_wake_of_tendsto h.land₁ h.land₂ (by linarith) (by linarith) ⟨hlt, by linarith⟩ hy hyx
  have hyW' := mem_wake_of_tendsto h.land₁ h.land₂ (by linarith) (by linarith)
    ⟨by linarith, by linarith⟩ hy' hyx'
  -- the data of the pair `θ_{n+1}` in `W_n`
  have hD : ∀ c ∈ MandelbrotSet, c ∈ wake (thetaN n) (1 - thetaN n) x → c ∉ misiurewiczTail (n + 1) →
      SideData (thetaN (n + 1)) (1 - thetaN (n + 1)) c := by
    intro c hcM hcW hcZ
    refine sideData_of_sideIn (by omega) hcM hcZ (hW' c hcM (subset_closure (h.sub hcW))) ?_
    rw [(two_mul_thetaN_sub n).1, (two_mul_thetaN_sub n).2]
    exact h.side c hcM hcW fun hc => hcZ (misiurewiczTail_mono (by omega) hc)
  obtain ⟨rA, hrA, hA⟩ := exists_paraRay_not_mem_finite (1 / 2) (finite_misiurewiczTail (n + 1))
  obtain ⟨rB, hrB, hB⟩ := exists_paraRay_not_mem_finite (1 - (thetaN n + thetaN (n + 1)) / 2)
    (finite_misiurewiczTail (n + 1))
  have hyy : y = conj y := paraRays_land_together hWo isPreconnected_wake (by linarith) (by linarith) hy hy'
    (fun r hr => hsec _ r hlt (by linarith) hr) (fun r hr => hsec _ r (by linarith) (by linarith) hr)
    hyW hyW' (finite_misiurewiczTail (n + 1))
    ⟨1 / 2, rA, hrA, h2', by linarith, hsec _ _ h2 (by linarith) hrA, hA⟩
    ⟨_, rB, hrB, by linarith, by linarith, hsec _ _ (by linarith) (by linarith) hrB, hB⟩
    (fun c hc hcM => hD c hcM hc.1 fun hcZ => hc.2 (Or.inr hcZ))
  rw [← hyy] at hy'
  have hsub := wake_subset_wake h.land₁ h.land₂ hy hy' (by linarith) hlt (by linarith) (by linarith)
  refine ⟨y, ⟨hy, hy', hsub.trans h.sub, ?_⟩, hsub⟩
  exact sideIn_of_wake hy hy' (by linarith) le_rfl le_rfl (by linarith) (finite_misiurewiczTail (n + 1))
    fun c hcM hcW hcZ => hD c hcM (hsub hcW) hcZ

end TipWake

/-- **The base of the induction**: level `2`, with the landing of the rays `1/3`, `2/3` on `M ∩ closure W_2`. -/
theorem exists_tipWake_two : ∃ x : ℂ, TipWake (wake (thetaN 2) (1 - thetaN 2) x) 2 x ∧
    ∀ c ∈ MandelbrotSet, c ∈ closure (wake (thetaN 2) (1 - thetaN 2) x) → ∃ z, ThirdsAt c z := by
  obtain ⟨x, -, h5, h7, H⟩ := exists_third_rays_data_second_wake
  have e : (1 : ℝ) - thetaN 2 = 7 / 12 := by rw [thetaN_two]; norm_num
  rw [← thetaN_two] at h5 H
  rw [← e] at h7 H
  obtain ⟨h1, h2⟩ := thetaN_bounds le_rfl
  have h13 : (1 : ℝ) - thetaN 1 = 2 / 3 := by rw [thetaN_one]; norm_num
  -- the side of the pair `1/3`, `2/3` in `W_2`
  have hside := sideIn_of_wake (a := thetaN 1) (b := 1 - thetaN 1) h5 h7 (by linarith)
    (thetaN_lt_succ 1).le (by linarith [thetaN_lt_succ 1]) (by rw [thetaN_one]; norm_num)
    (finite_misiurewiczTail 2) (by
      intro c hcM hcW hcZ
      obtain ⟨z, hz1, hz2, hfz, hrep⟩ := H c hcM (subset_closure hcW)
      rw [h13, thetaN_one]
      refine ⟨z, z, 0, 2, 1, 2, by norm_num, by norm_num, by norm_num, by simpa using hz1,
        by simpa using hz2, hrep, hz1, hz2, by simp, ?_⟩
      rintro rfl
      exact hcZ ⟨0, by omega, by simp [Function.iterate_succ_apply, hfz]⟩)
  refine ⟨x, ⟨h5, h7, Subset.rfl, ?_⟩, H⟩
  refine sideIn_of_wake h5 h7 (by linarith) le_rfl le_rfl (by linarith) (finite_misiurewiczTail 2) ?_
  intro c hcM hcW hcZ
  refine sideData_of_sideIn le_rfl hcM hcZ (H c hcM (subset_closure hcW)) ?_
  rw [(two_mul_thetaN_sub 1).1, (two_mul_thetaN_sub 1).2]
  exact hside c hcM hcW hcZ

/-- **The wakes around the tip.** There are real `x_n`, `n ≥ 2`, at which the parameter rays `θ_n`, `1 - θ_n` land
together; the wakes `W_n` decrease; on `M ∩ closure W_2` the rays `1/3`, `2/3` land together at a repelling fixed
point; and `c ∈ M ∩ W_n` off the finite set `Z_n` is on the side `(θ_n, 1 - θ_n)` of the dynamical pair. -/
theorem exists_tipWakes : ∃ x : ℕ → ℂ,
    (∀ n, 2 ≤ n → TipWake (wake (thetaN 2) (1 - thetaN 2) (x 2)) n (x n)) ∧
    (∀ n, 2 ≤ n → wake (thetaN (n + 1)) (1 - thetaN (n + 1)) (x (n + 1)) ⊆
      wake (thetaN n) (1 - thetaN n) (x n)) ∧
    ∀ c ∈ MandelbrotSet, c ∈ closure (wake (thetaN 2) (1 - thetaN 2) (x 2)) → ∃ z, ThirdsAt c z := by
  obtain ⟨x₂, h₂, H⟩ := exists_tipWake_two
  have hex : ∀ n, 2 ≤ n → ∃ y, TipWake (wake (thetaN 2) (1 - thetaN 2) x₂) n y := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨x₂, h₂⟩
    | succ n hn ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨y', hy', -⟩ := hy.succ hn H
      exact ⟨y', hy'⟩
  choose! x hx using hex
  have e : x 2 = x₂ := tendsto_nhds_unique (hx 2 le_rfl).land₁ h₂.land₁
  rw [← e] at H hx
  refine ⟨x, hx, fun n hn => ?_, H⟩
  obtain ⟨y, hy, hsub⟩ := (hx n hn).succ hn H
  rwa [tendsto_nhds_unique hy.land₁ (hx (n + 1) (by omega)).land₁] at hsub

end

end MLC.Quadratic
