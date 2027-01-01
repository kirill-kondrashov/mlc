import MlcUnconditional.HoleClasses

/-!
# Collars of the marks

For stage 7 of `docs/plans/bounded_satellites.md`; Section 11 of `docs/independent` (the stable system). No code of Kurik, no result of Jaswal.

Let `R` be the covering of `Y` in the coordinate of the annular cover at a hole `K` (`RingEnd`), and `Q` another covering of `Y` by the half plane. The sectors `m '' {arg z < θ}`, for the real Möbius maps `m` with `Q ∘ m = R`, are the collars of the marks of `Q` over `K`.

* `moebius_of_arg`: a real Möbius map that keeps the argument on an open set is a dilation.
* **`sector_eq_or_disjoint`**: two collars are equal or disjoint.
* **`exists_sector`**: a connected set in the half plane over points close to `K` lies in one collar. So it determines a mark. This is used to compare the classes of arcs in a domain and in a smaller one.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

/-- The collar given by `m`. -/
noncomputable def sector (m : Moebius) (θ : ℝ) : Set ℂ := m.onPlane '' {z | z ∈ upper ∧ arg z < θ}

/-- **A real Möbius map that keeps the argument is a dilation.** -/
theorem moebius_of_arg {h : Moebius} {U : Set ℂ} (hU : IsOpen U) (hUu : U ⊆ upper) (hne : U.Nonempty) (ha : ∀ z ∈ U, arg (h.onPlane z) = arg z) : h.q = 0 ∧ h.r = 0 ∧ h.p * h.s = 1 := by
  have hdet := h.det
  have key : ∀ x y : ℝ, ((x : ℂ) + y * I) ∈ U → h.p * h.r * (x ^ 2 + y ^ 2) + 2 * (h.q * h.r) * x + h.q * h.s = 0 := fun x y hz => by
    set z : ℂ := (x : ℂ) + y * I with hz'
    have hzu : 0 < z.im := hUu hz
    have hy : z.im = y := by simp [hz']
    have hx : z.re = x := by simp [hz']
    have hw := h.onPlane_im hzu
    have hz0 : z ≠ 0 := fun e => by rw [e] at hzu; simp at hzu
    have hw0 : h.onPlane z ≠ 0 := fun e => by rw [e] at hw; simp at hw
    -- equal arguments
    have h1 : (h.onPlane z).im * z.re = (h.onPlane z).re * z.im := by
      have e := (arg_eq_arg_iff hw0 hz0).1 (ha z hz)
      have h2 : z = ((‖z‖ / ‖h.onPlane z‖ : ℝ) : ℂ) * h.onPlane z := by push_cast; exact e.symm
      set t : ℝ := ‖z‖ / ‖h.onPlane z‖ with ht
      have h3 : z.re = t * (h.onPlane z).re := by conv_lhs => rw [h2]
                                                  simp
      have h4 : z.im = t * (h.onPlane z).im := by conv_lhs => rw [h2]
                                                  simp
      rw [h3, h4]; ring
    have hd : ((h.r : ℂ) * z + h.s) ≠ 0 := Moebius.den_ne (g := h) hzu
    have h5 : h.onPlane z * ((h.r : ℂ) * z + h.s) = h.p * z + h.q := by rw [Moebius.onPlane, div_mul_cancel₀ _ hd]
    have h6 := congrArg re h5
    have h7 := congrArg im h5
    simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, hx, hy] at h6 h7 h1
    rw [hy] at hzu
    set a := (h.onPlane z).re
    set b := (h.onPlane z).im
    have hb : 0 < b := hw
    have E1 : b * h.r * (x ^ 2 + y ^ 2) = -(h.q * y) := by linear_combination -y * h6 + x * h7 - h.s * h1
    have E2 : y * (b * (2 * h.r * x + h.s)) = y * (h.p * y) := by linear_combination y * h7 + (h.r * y) * h1
    have E3 : b * (2 * h.r * x + h.s) = h.p * y := mul_left_cancel₀ hzu.ne' E2
    have h8 : b * (h.p * h.r * (x ^ 2 + y ^ 2) + 2 * (h.q * h.r) * x + h.q * h.s) = 0 := by linear_combination h.p * E1 + h.q * E3
    exact (mul_eq_zero.1 h8).resolve_left hb.ne'
  -- the polynomial vanishes on an open set
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  set x := z₀.re
  set y := z₀.im
  have hy : 0 < y := hUu hz₀
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := half_pos hε
  have hmem : ∀ a b : ℝ, |a| + |b| < ε → (((x + a : ℝ) : ℂ) + ((y + b : ℝ) : ℂ) * I) ∈ U := fun a b hab => hB (by
    rw [mem_ball, dist_eq_norm]
    have e : ((x + a : ℝ) : ℂ) + ((y + b : ℝ) : ℂ) * I - z₀ = (a : ℂ) + (b : ℂ) * I := by
      conv_lhs => rw [← re_add_im z₀]
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    simpa using hab)
  have k0 := key _ _ (hmem 0 0 (by simpa using hε))
  have k1 := key _ _ (hmem 0 δ (by rw [abs_zero, abs_of_pos hδ0]; linarith))
  have k2 := key _ _ (hmem δ 0 (by rw [abs_zero, abs_of_pos hδ0]; linarith))
  have hA : h.p * h.r = 0 := by
    have e : h.p * h.r * (δ * (2 * y + δ)) = 0 := by linear_combination k1 - k0
    exact (mul_eq_zero.1 e).resolve_right (by positivity)
  have hBq : h.q * h.r = 0 := by
    have e : h.q * h.r * (2 * δ) = 0 := by linear_combination k2 - k0 - (2 * x * δ + δ ^ 2) * hA
    exact (mul_eq_zero.1 e).resolve_right (by positivity)
  have hCq : h.q * h.s = 0 := by linear_combination k0 - ((x + 0) ^ 2 + (y + 0) ^ 2) * hA - 2 * (x + 0) * hBq
  have h1 : h.p * h.s = 1 := by linear_combination hdet + hBq
  have hp : h.p ≠ 0 := fun e => by rw [e, zero_mul] at h1; exact zero_ne_one h1
  have hs : h.s ≠ 0 := fun e => by rw [e, mul_zero] at h1; exact zero_ne_one h1
  exact ⟨(mul_eq_zero.1 hCq).resolve_right hs, (mul_eq_zero.1 hA).resolve_left hp, h1⟩

lemma isOpen_low (θ : ℝ) : IsOpen {z : ℂ | z ∈ upper ∧ arg z < θ} := by
  have h1 : ContinuousOn arg upper := fun z hz => (continuousAt_arg (.inr (ne_of_gt hz))).continuousWithinAt
  exact h1.isOpen_inter_preimage isOpen_upper isOpen_Iio

lemma isOpen_sector (m : Moebius) (θ : ℝ) : IsOpen (sector m θ) := by
  have e : sector m θ = upper ∩ m.inv.onPlane ⁻¹' {z | z ∈ upper ∧ arg z < θ} := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨Moebius.onPlane_im hw.1, by rw [mem_preimage, Moebius.onPlane_inv hw.1]; exact hw⟩
    · rintro ⟨hz, hzw⟩
      refine ⟨_, hzw, ?_⟩
      have := Moebius.onPlane_inv (g := m.inv) hz
      rwa [Moebius.inv_inv] at this
  rw [e]
  have h1 : ContinuousOn m.inv.onPlane upper := continuousOn_onPlane (g := m.inv)
  exact h1.isOpen_inter_preimage isOpen_upper (isOpen_low θ)

variable {Q R : ℂ → ℂ} {θ₀ θ : ℝ}

/-- **Two collars are equal or disjoint.** -/
theorem sector_eq_or_disjoint (hsep : ∀ z ∈ upper, ∀ w ∈ upper, arg z < θ₀ → arg w < θ₀ → R z = R w → arg z = arg w) (hθ : θ ≤ θ₀) {m m' : Moebius} (hm : ∀ z ∈ upper, Q (m.onPlane z) = R z) (hm' : ∀ z ∈ upper, Q (m'.onPlane z) = R z) :
    sector m θ = sector m' θ ∨ Disjoint (sector m θ) (sector m' θ) := by
  by_cases hd : Disjoint (sector m θ) (sector m' θ)
  · exact .inr hd
  left
  obtain ⟨_, ⟨z, ⟨hz, hza⟩, rfl⟩, ⟨w, ⟨hw, hwa⟩, e⟩⟩ := not_disjoint_iff.1 hd
  set h := m.inv.comp m' with hh
  have hhu : ∀ v ∈ upper, h.onPlane v = m.inv.onPlane (m'.onPlane v) := fun v hv => Moebius.onPlane_comp hv
  have hmh : ∀ v ∈ upper, m.onPlane (h.onPlane v) = m'.onPlane v := fun v hv => by
    rw [hhu v hv]
    have := Moebius.onPlane_inv (g := m.inv) (Moebius.onPlane_im (g := m') hv)
    rwa [Moebius.inv_inv] at this
  have hhw : h.onPlane w = z := by rw [hhu w hw, e, Moebius.onPlane_inv hz]
  -- an open set on which `h` keeps the argument
  have hO : IsOpen ({v | v ∈ upper ∧ arg v < θ} ∩ sector h.inv θ) := (isOpen_low θ).inter (isOpen_sector _ _)
  have hin : ∀ v ∈ sector h.inv θ, h.onPlane v ∈ upper ∧ arg (h.onPlane v) < θ := by
    rintro _ ⟨u, hu, rfl⟩
    have := Moebius.onPlane_inv (g := h.inv) hu.1
    rw [Moebius.inv_inv] at this
    rw [this]; exact hu
  obtain ⟨h1, h2, h3⟩ := moebius_of_arg hO (fun v hv => hv.1.1) ⟨w, ⟨hw, hwa⟩, z, ⟨hz, hza⟩, by rw [← hhw, Moebius.onPlane_inv hw]⟩ fun v hv => by
    obtain ⟨a1, a2⟩ := hin v hv.2
    refine hsep _ a1 _ hv.1.1 (a2.trans_le hθ) (hv.1.2.trans_le hθ) ?_
    rw [← hm _ a1, hmh v hv.1.1, hm' v hv.1.1]
  -- so it is a dilation
  have hp : 0 < h.p ^ 2 := by
    have : h.p ≠ 0 := fun e => by rw [e, zero_mul] at h3; exact zero_ne_one h3
    positivity
  have hdil : ∀ v, h.onPlane v = ((h.p ^ 2 : ℝ) : ℂ) * v := fun v => by
    have hs : (h.s : ℂ) ≠ 0 := by
      have : h.s ≠ 0 := fun e => by rw [e, mul_zero] at h3; exact zero_ne_one h3
      exact_mod_cast this
    have h3' : (h.p : ℂ) * h.s = 1 := by exact_mod_cast h3
    rw [Moebius.onPlane, h1, h2, div_eq_iff (by simpa using hs)]
    push_cast
    linear_combination -(h.p : ℂ) * v * h3'
  have harg : ∀ v, arg (h.onPlane v) = arg v := fun v => by rw [hdil, arg_real_mul _ hp]
  ext a; constructor
  · rintro ⟨u, ⟨hu, hua⟩, rfl⟩
    have h4 : ((h.p ^ 2 : ℝ) : ℂ)⁻¹ * u ∈ upper := by
      show 0 < (((h.p ^ 2 : ℝ) : ℂ)⁻¹ * u).im
      rw [← ofReal_inv, im_ofReal_mul]; exact mul_pos (inv_pos.2 hp) hu
    have h5 : h.onPlane (((h.p ^ 2 : ℝ) : ℂ)⁻¹ * u) = u := by rw [hdil, mul_inv_cancel_left₀ (by exact_mod_cast hp.ne')]
    exact ⟨_, ⟨h4, by rw [← harg, h5]; exact hua⟩, by rw [← hmh _ h4, h5]⟩
  · rintro ⟨u, ⟨hu, hua⟩, rfl⟩
    exact ⟨h.onPlane u, ⟨Moebius.onPlane_im hu, by rw [harg]; exact hua⟩, hmh u hu⟩

/-- **A connected set close to the hole is in one collar.** -/
theorem exists_sector {P P₁ : ℂ → ℂ} {Y K : Set ℂ} {l : ℝ} (hP : IsDiscCov P (ball 0 1) Y) (hP₁ : IsDiscCov P₁ (ball 0 1) Y) (hY : IsOpen Y) (hYc : IsPreconnected Y) (hK : RingEnd (P₁ ∘ uncayley) Y K l) :
    ∃ θ₀ > 0, ∀ θ ∈ Ioc 0 θ₀, ∃ ε > 0, ∀ A ⊆ upper, IsPreconnected A → A.Nonempty → (∀ z ∈ A, infDist ((P ∘ uncayley) z) K < ε) → ∃ m : Moebius, (∀ z ∈ upper, (P ∘ uncayley) (m.onPlane z) = (P₁ ∘ uncayley) z) ∧ A ⊆ sector m θ ∧
      ∀ m' : Moebius, (∀ z ∈ upper, (P ∘ uncayley) (m'.onPlane z) = (P₁ ∘ uncayley) z) → (A ∩ sector m' θ).Nonempty → sector m' θ = sector m θ := by
  obtain ⟨θ₀, hθ₀, hsep⟩ := hK.sep
  -- one map between the coverings
  obtain ⟨g, hg, hgP⟩ := exists_aut hP hP₁ hY hYc
  obtain ⟨μ, hμ⟩ := exists_moebius hg
  have hμQ : ∀ z ∈ upper, (P ∘ uncayley) (μ.onPlane z) = (P₁ ∘ uncayley) z := fun z hz => by
    have h1 := hμ _ (uncayley_mem hz)
    rw [cayley_uncayley hz] at h1
    rw [Function.comp_apply, Function.comp_apply, ← h1, uncayley_cayley (hg.mapsTo (uncayley_mem hz)), hgP _ (uncayley_mem hz)]
  refine ⟨θ₀, hθ₀, fun θ hθ => ?_⟩
  obtain ⟨ε, hε, hnear⟩ := hK.near θ hθ.1
  refine ⟨ε, hε, fun A hA hAc hAn hAε => ?_⟩
  -- every point is in a collar
  have hcov : ∀ z ∈ A, ∃ m : Moebius, (∀ z ∈ upper, (P ∘ uncayley) (m.onPlane z) = (P₁ ∘ uncayley) z) ∧ z ∈ sector m θ := fun z hz => by
    obtain ⟨w, hw, hwa, e⟩ := hnear _ (hP.halfPlane.2.1 (hA hz)) (hAε z hz)
    obtain ⟨k, k1, k2, -⟩ := hP.halfPlane.2.2.2 _ (Moebius.onPlane_im (g := μ) hw) _ (hA hz) ((hμQ w hw).trans e)
    refine ⟨k.comp μ, fun v hv => ?_, w, ⟨hw, hwa⟩, ?_⟩
    · rw [Moebius.onPlane_comp hv, k2 _ (Moebius.onPlane_im hv), hμQ v hv]
    · rw [Moebius.onPlane_comp hw, k1]
  obtain ⟨z₀, hz₀⟩ := hAn
  obtain ⟨m, hm, hzm⟩ := hcov z₀ hz₀
  have hor := fun (m' : Moebius) (hm' : ∀ z ∈ upper, (P ∘ uncayley) (m'.onPlane z) = (P₁ ∘ uncayley) z) => sector_eq_or_disjoint (θ := θ) hsep hθ.2 hm hm'
  have hsub : A ⊆ sector m θ := by
    set 𝓜 : Set Moebius := {m' | (∀ z ∈ upper, (P ∘ uncayley) (m'.onPlane z) = (P₁ ∘ uncayley) z) ∧ Disjoint (sector m θ) (sector m' θ)} with h𝓜
    have hO : IsOpen (⋃ m' ∈ 𝓜, sector m' θ) := isOpen_biUnion fun m' _ => isOpen_sector m' θ
    have hd : Disjoint (sector m θ) (⋃ m' ∈ 𝓜, sector m' θ) := disjoint_iUnion₂_right.2 fun m' (h : m' ∈ 𝓜) => h.2
    refine hAc.subset_left_of_subset_union (isOpen_sector m θ) hO hd (fun z hz => ?_) ⟨z₀, hz₀, hzm⟩
    obtain ⟨m', hm', hz'⟩ := hcov z hz
    rcases hor m' hm' with h | h
    · exact .inl (h ▸ hz')
    · exact .inr (mem_iUnion₂.2 ⟨m', ⟨hm', h⟩, hz'⟩)
  refine ⟨m, hm, hsub, fun m' hm' ⟨z, hz, hz'⟩ => ?_⟩
  rcases hor m' hm' with h | h
  · exact h.symm
  · exact absurd hz' (disjoint_left.1 h (hsub hz))

end MLC.Waves
