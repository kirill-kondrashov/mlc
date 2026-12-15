import Mlc.Foundations.FDynPuzzle

/-!
# The puzzle pieces are simply connected (in the sense of winding numbers)

Let `c ∈ M`, `ψ` an inverse Böttcher coordinate and `d` a ray datum at a fixed point `α`
(`FDynPuzzle.lean`). The piece `P_n(x)` of depth `n` is a connected component of the open set
`D_n = {G < ρ / 2^n} ∖ f^{-n}(Γ)`. This file proves that **every point outside a piece lies in an
unbounded connected set disjoint from the piece**, hence (by `windingNumber_eq_zero_of_not_isBounded`)
that **every loop in a piece has winding number `0` around every point outside it**: the pieces are
simply connected in the sense in which the repository uses simple connectivity
(holomorphic logarithms and branches from winding numbers, `exists_holomorphic_log_of_loops`).
No Riemann–Hurwitz formula is needed.

The proof: the complement of `D_n` is `{G ≥ ρ/2^n} ∪ f^{-n}(Γ)`, and every point of it lies on an
unbounded connected subset of it:

* a point of `{G ≥ ρ/2^n}` on the tail of its external ray;
* a point of `f^{-n}(Γ)` off `K_c` on its external ray (the preimages of the rays of `Θ` are the rays
  `θ'` with `2^n θ' ≡ θ`, by the injectivity of `ψ`);
* a point `z` of `f^{-n}(α)` on a ray that lands at `z`: every such `z` is the landing point of a
  preimage ray, by induction on `n`, because `ψ` is odd, so the two rays `θ'/2` and `θ'/2 + 1/2` land
  at `w` and `-w`, the two preimages of the landing point of the ray `θ'`.

A point of another component `Q` of `D_n` is joined to the complement of `D_n` through a boundary
point of `Q`.
-/

open Complex Filter Topology Metric Set
open scoped Real
open MLC.Foundations.Wind

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

/-! ## The exterior of the unit disc and the oddness of `ψ` -/

lemma isPreconnected_exterior : IsPreconnected {w : ℂ | 1 < ‖w‖} := by
  have hset : {w : ℂ | 1 < ‖w‖} = Complex.exp '' {z : ℂ | 0 < z.re} := by
    ext w
    constructor
    · intro hw
      have hw0 : w ≠ 0 := by
        rintro rfl
        simp at hw
        linarith
      refine ⟨Complex.log w, ?_, Complex.exp_log hw0⟩
      show 0 < (Complex.log w).re
      rw [Complex.log_re]
      exact Real.log_pos hw
    · rintro ⟨z, hz, rfl⟩
      show 1 < ‖Complex.exp z‖
      rw [Complex.norm_exp]
      exact Real.one_lt_exp_iff.2 hz
  rw [hset]
  exact ((convex_halfSpace_re_gt 0).isPreconnected).image _ Complex.continuous_exp.continuousOn

/-- **`ψ` is odd** (for `c ∈ M`): `ψ (-w) = - ψ w`. Indeed `ψ(-w)² = ψ(w)²` by the functional
equation, so `ψ(-w) / ψ(w) = ± 1` is constant on the connected exterior of the disc, and equals
`-1` at infinity because `ψ w / w → 1`. -/
lemma IsInvBottcher.odd (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) {w : ℂ} (hw : 1 < ‖w‖) :
    ψ (-w) = -ψ w := by
  have hψne : ∀ w : ℂ, 1 < ‖w‖ → ψ w ≠ 0 := fun w hw h0 => h.not_mem w hw (h0 ▸ (hc : (0 : ℂ) ∈ K c))
  have hsq : ∀ w : ℂ, 1 < ‖w‖ → ψ (-w) ^ 2 = ψ w ^ 2 := by
    intro w hw
    have h1 := h.sq (-w) (by rwa [norm_neg])
    have h2 := h.sq w hw
    rw [neg_sq] at h1
    simp only [fc] at h1 h2
    linear_combination h2 - h1
  set U : Set ℂ := {w : ℂ | 1 < ‖w‖} with hU
  set g : ℂ → ℂ := fun w => ψ (-w) / ψ w with hg
  have hgc : ContinuousOn g U := by
    refine ContinuousOn.div ?_ h.diff.continuousOn (fun w hw => hψne w hw)
    exact h.diff.continuousOn.comp continuous_neg.continuousOn
      (fun w hw => by simpa [hU] using hw)
  have hgmaps : MapsTo g U {1, -1} := by
    intro w hw
    have hne := hψne w hw
    have : (g w - 1) * (g w + 1) = 0 := by
      have : g w ^ 2 = 1 := by
        simp only [hg]
        rw [div_pow, hsq w hw, div_self (pow_ne_zero 2 hne)]
      linear_combination this
    rcases mul_eq_zero.1 this with h1 | h1
    · left; linear_combination h1
    · right; exact Set.mem_singleton_iff.2 (by linear_combination h1)
  have hconst : ∀ {x y : ℂ}, x ∈ U → y ∈ U → g x = g y := fun hx hy =>
    isPreconnected_exterior.constant_of_mapsTo (Set.Finite.isDiscrete (Set.toFinite _))
      hgc hgmaps hx hy
  -- the value at a large real point
  obtain ⟨R', hR'⟩ := h.asymp (1 / 2) (by norm_num)
  set w₀ : ℂ := ((max R' 1 + 1 : ℝ) : ℂ) with hw₀
  have hw₀n : ‖w₀‖ = max R' 1 + 1 := by
    rw [hw₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hw₀U : w₀ ∈ U := by
    show 1 < ‖w₀‖
    rw [hw₀n]; linarith [le_max_right R' 1]
  have hw₀ne : w₀ ≠ 0 := norm_pos_iff.1 (by linarith [le_max_right R' 1])
  have ha := hR' (-w₀) (by rw [norm_neg, hw₀n]; linarith [le_max_left R' 1])
  have hb := hR' w₀ (by rw [hw₀n]; linarith [le_max_left R' 1])
  have hre : ∀ x : ℂ, ‖x - 1‖ < 1 / 2 → 1 / 2 < x.re := by
    intro x hx
    have := Complex.abs_re_le_norm (x - 1)
    simp only [Complex.sub_re, Complex.one_re] at this
    have := (abs_lt.1 (lt_of_le_of_lt this hx)).1
    linarith
  have hgw₀ : g w₀ = -1 := by
    rcases Set.mem_insert_iff.1 (hgmaps hw₀U) with h1 | h1
    · exfalso
      have h1' : ψ (-w₀) = ψ w₀ := (div_eq_one_iff_eq (hψne w₀ hw₀U)).1 h1
      have hab : ψ (-w₀) / (-w₀) = -(ψ w₀ / w₀) := by
        rw [h1', div_neg]
      have h2 := hre _ ha
      have h3 := hre _ hb
      rw [hab, Complex.neg_re] at h2
      linarith
    · exact Set.mem_singleton_iff.1 h1
  have := hconst hw hw₀U
  have h4 : g w = -1 := by rw [this, hgw₀]
  simp only [hg] at h4
  rw [div_eq_iff (hψne w hw)] at h4
  rw [h4]; ring

/-! ## Points of the exterior lie on rays; the rays `θ + 1/2` are the opposites -/

/-- Every point outside `K_c` is on an external ray. -/
lemma IsInvBottcher.exists_extRay (h : IsInvBottcher c ψ) {z : ℂ} (hz : z ∉ K c) :
    ∃ θ s : ℝ, 0 < s ∧ extRay ψ θ s = z := by
  obtain ⟨w, hw, rfl⟩ := h.surj z hz
  have hw0 : 0 < ‖w‖ := by linarith
  refine ⟨w.arg / (2 * π), Real.log ‖w‖, Real.log_pos hw, ?_⟩
  unfold extRay
  congr 1
  have h1 : (((2 * π * (w.arg / (2 * π)) : ℝ)) : ℂ) = (w.arg : ℂ) := by
    congr 1
    field_simp
  rw [h1, add_comm, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hw0]
  exact Complex.norm_mul_exp_arg_mul_I w

/-- The ray of angle `θ + 1/2` is the opposite of the ray of angle `θ`. -/
lemma IsInvBottcher.extRay_add_half (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) (θ : ℝ)
    {s : ℝ} (hs : 0 < s) : extRay ψ (θ + 1 / 2) s = -extRay ψ θ s := by
  unfold extRay
  have : Complex.exp (((2 * π * (θ + 1 / 2) : ℝ) : ℂ) * I + (s : ℂ)) =
      -Complex.exp (((2 * π * θ : ℝ) : ℂ) * I + (s : ℂ)) := by
    have h2 : (((2 * π * (θ + 1 / 2) : ℝ) : ℂ) * I + (s : ℂ)) =
        (((2 * π * θ : ℝ) : ℂ) * I + (s : ℂ)) + (π : ℂ) * I := by
      push_cast; ring
    rw [h2, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [this]
  exact h.odd hc (one_lt_norm_exp_ray hs)

/-- A set containing points of arbitrarily large potential is unbounded. -/
lemma not_isBounded_of_green {S : Set ℂ} (hS : ∀ M : ℝ, ∃ z ∈ S, M ≤ green_function c z) :
    ¬ Bornology.IsBounded S := by
  intro hb
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (continuous_green_function c).continuousOn
  obtain ⟨z, hzS, hz⟩ := hS (C + 1)
  have := hC z (hr hzS)
  rw [Real.norm_eq_abs, abs_of_nonneg (green_function_nonneg c z)] at this
  linarith

/-- The tail of an external ray is unbounded. -/
lemma IsInvBottcher.not_isBounded_ray (h : IsInvBottcher c ψ) (θ : ℝ) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ¬ Bornology.IsBounded (extRay ψ θ '' Ici s₀) := by
  refine not_isBounded_of_green (c := c) fun M => ⟨extRay ψ θ (max M s₀), ⟨_, mem_Ici.2 (le_max_right _ _), rfl⟩, ?_⟩
  rw [h.green_extRay θ (lt_of_lt_of_le hs₀ (le_max_right _ _))]
  exact le_max_left _ _

/-! ## Landing points of the preimage rays -/

namespace RayData

variable (d : RayData c ψ)

lemma α_mem_Γ : d.α ∈ d.Γ := Or.inl rfl

lemma extRay_mem_Γ {θ : ℚ} (hθ : θ ∈ d.Θ) {u : ℝ} (hu : 0 < u) :
    extRay ψ (θ : ℝ) u ∈ d.Γ :=
  Or.inr (mem_iUnion₂.2 ⟨θ, hθ, u, mem_Ici.2 hu.le, rayG_of_ne _ _ _ hu.ne'⟩)

lemma mem_Γ_cases {z : ℂ} (hz : z ∈ d.Γ) :
    z = d.α ∨ ∃ θ ∈ d.Θ, ∃ s : ℝ, 0 < s ∧ z = extRay ψ (θ : ℝ) s := by
  rcases hz with hz | hz
  · exact Or.inl hz
  · simp only [mem_iUnion] at hz
    obtain ⟨θ, hθ, s, hs, rfl⟩ := hz
    rcases (mem_Ici.1 hs).eq_or_lt with h0 | hpos
    · subst h0
      left
      rw [rayG_zero]
    · right
      exact ⟨θ, hθ, s, hpos, rayG_of_ne _ _ _ hpos.ne'⟩

/-- **Every point of `f^{-n}(α)` is the landing point of a preimage ray.** By induction on `n`:
if `z' = f z` is the landing point of the ray `θ'`, the rays `θ'/2` and `θ'/2 + 1/2` land (all
rational rays land) at points `w`, `-w` (`ψ` is odd) with `f w = z'`, so `z = ± w`. -/
lemma exists_landing_preimage (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) :
    ∀ (n : ℕ) (z : ℂ), (fc c)^[n] z = d.α →
      ∃ (θ' θ : ℚ) (m : ℤ), θ ∈ d.Θ ∧ (2 : ℝ) ^ n * θ' = θ + m ∧
        Tendsto (extRay ψ (θ' : ℝ)) (𝓝[>] 0) (𝓝 z) := by
  intro n
  induction n with
  | zero =>
    intro z hz
    obtain ⟨θ, hθ⟩ := d.nonempty
    refine ⟨θ, θ, 0, hθ, by simp, ?_⟩
    have : z = d.α := by simpa using hz
    rw [this]
    exact d.land θ hθ
  | succ n ih =>
    intro z hz
    rw [Function.iterate_succ_apply] at hz
    obtain ⟨θ₀, θ, m, hθ, hm, hland⟩ := ih (fc c z) hz
    obtain ⟨w₀, hw₀⟩ := h.extRay_lands_rat (θ₀ / 2)
    obtain ⟨w₁, hw₁⟩ := h.extRay_lands_rat (θ₀ / 2 + 1 / 2)
    have hw₀' : Tendsto (extRay ψ ((θ₀ : ℝ) / 2)) (𝓝[>] 0) (𝓝 w₀) := by simpa using hw₀
    have hw₁' : Tendsto (extRay ψ ((θ₀ : ℝ) / 2 + 1 / 2)) (𝓝[>] 0) (𝓝 w₁) := by simpa using hw₁
    have hw₁eq : w₁ = -w₀ := by
      have h1 : Tendsto (extRay ψ ((θ₀ : ℝ) / 2 + 1 / 2)) (𝓝[>] 0) (𝓝 (-w₀)) := by
        refine hw₀'.neg.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (h.extRay_add_half hc _ (show (0 : ℝ) < s from hs)).symm
      exact tendsto_nhds_unique hw₁' h1
    have hdbl : Tendsto (fun s => extRay ψ (θ₀ : ℝ) (2 ^ 1 * s)) (𝓝[>] 0)
        (𝓝 ((fc c)^[1] w₀)) :=
      h.tendsto_iterate_extRay (θ := (θ₀ : ℝ) / 2) (θ' := (θ₀ : ℝ)) 1 0 (by push_cast; ring) hw₀'
    have hdbl2 : Tendsto (fun s => extRay ψ (θ₀ : ℝ) (2 ^ 1 * s)) (𝓝[>] 0) (𝓝 (fc c z)) :=
      hland.comp (tendsto_two_pow_mul_nhdsWithin 1)
    have hfw : (fc c)^[1] w₀ = fc c z := tendsto_nhds_unique hdbl hdbl2
    simp only [Function.iterate_one, fc] at hfw
    have hsq : z ^ 2 = w₀ ^ 2 := by linear_combination -hfw
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hzw | hzw
    · refine ⟨θ₀ / 2, θ, m, hθ, ?_, ?_⟩
      · push_cast
        rw [pow_succ]
        linarith
      · rw [hzw]; simpa using hw₀
    · refine ⟨θ₀ / 2 + 1 / 2, θ, m + 2 ^ n, hθ, ?_, ?_⟩
      · push_cast
        rw [pow_succ]
        linarith
      · rw [hzw, ← hw₁eq]; simpa using hw₁

/-! ## The complement of a domain consists of unbounded connected pieces -/

lemma exists_unbounded_of_not_mem_domain (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet)
    {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {a : ℂ} (ha : a ∉ (d.toBase h hρ).domain n) :
    ∃ S : Set ℂ, a ∈ S ∧ IsPreconnected S ∧ ¬ Bornology.IsBounded S ∧
      S ⊆ ((d.toBase h hρ).domain n)ᶜ := by
  have hcomp : ρ ≤ green_function c ((fc c)^[n] a) ∨ (fc c)^[n] a ∈ d.Γ := by
    by_contra hcon
    push_neg at hcon
    exact ha ⟨hcon.1, hcon.2⟩
  have hnot : ∀ z, (ρ ≤ green_function c ((fc c)^[n] z) ∨ (fc c)^[n] z ∈ d.Γ) →
      z ∈ ((d.toBase h hρ).domain n)ᶜ := by
    intro z hz hzd
    rcases hz with hz | hz
    · exact (not_lt.2 hz) hzd.1
    · exact hzd.2 hz
  rcases hcomp with hG | hΓ
  · -- a point of the exterior of potential at least `ρ / 2^n`: the tail of its ray
    have hGit : green_function c ((fc c)^[n] a) = 2 ^ n * green_function c a :=
      PuzzleBase.green_iterate n a
    have hGa : 0 < green_function c a := by
      by_contra hle
      have := green_function_nonneg c a
      have h0 : green_function c a = 0 := le_antisymm (not_lt.1 hle) this
      rw [h0] at hGit
      linarith
    have haK : a ∉ K c := (green_function_pos_iff_not_mem_K c a).1 hGa
    obtain ⟨θ, s, hs, hEq⟩ := h.exists_extRay haK
    have hsG : green_function c a = s := by rw [← hEq]; exact h.green_extRay θ hs
    refine ⟨extRay ψ θ '' Ici s, ⟨s, mem_Ici.2 le_rfl, hEq⟩, ?_, h.not_isBounded_ray θ hs, ?_⟩
    · exact isPreconnected_Ici.image _
        ((h.extRay_continuousOn θ).mono fun t ht => lt_of_lt_of_le hs ht)
    · rintro _ ⟨t, ht, rfl⟩
      refine hnot _ (Or.inl ?_)
      have ht0 : 0 < t := lt_of_lt_of_le hs ht
      rw [PuzzleBase.green_iterate, h.green_extRay θ ht0]
      rw [hGit, hsG] at hG
      have : (2 : ℝ) ^ n * s ≤ 2 ^ n * t := mul_le_mul_of_nonneg_left (mem_Ici.1 ht) (by positivity)
      linarith
  · rcases d.mem_Γ_cases hΓ with hα | ⟨θ, hθ, s, hs, heq⟩
    · -- `f^n a = α`: `a` is the landing point of a preimage ray
      obtain ⟨θ', θ, m, hθ, hm, hland⟩ := d.exists_landing_preimage h hc n a hα
      refine ⟨rayG ψ a (θ' : ℝ) '' Ici 0, ⟨0, mem_Ici.2 le_rfl, rayG_zero _ _ _⟩,
        isPreconnected_Ici.image _ (h.continuousOn_rayG hland), ?_, ?_⟩
      · have hsub : extRay ψ (θ' : ℝ) '' Ici 1 ⊆ rayG ψ a (θ' : ℝ) '' Ici 0 := by
          rintro _ ⟨t, ht, rfl⟩
          have ht1 : (1 : ℝ) ≤ t := mem_Ici.1 ht
          exact ⟨t, mem_Ici.2 (by linarith), rayG_of_ne _ _ _ (by linarith)⟩
        exact fun hb => h.not_isBounded_ray (θ' : ℝ) one_pos (hb.subset hsub)
      · rintro _ ⟨t, ht, rfl⟩
        rcases (mem_Ici.1 ht).eq_or_lt with h0 | hpos
        · subst h0
          rw [rayG_zero]
          exact hnot _ (Or.inr (by rw [hα]; exact d.α_mem_Γ))
        · rw [rayG_of_ne _ _ _ hpos.ne']
          refine hnot _ (Or.inr ?_)
          rw [h.iterate_extRay (θ' : ℝ) hpos n (θ : ℝ) (-m) (by push_cast; linarith)]
          exact d.extRay_mem_Γ hθ (by positivity)
    · -- `f^n a` is on a ray of `Θ`: `a` is on a preimage ray
      have hGit : green_function c ((fc c)^[n] a) = 2 ^ n * green_function c a :=
        PuzzleBase.green_iterate n a
      have hGa : 0 < green_function c a := by
        by_contra hle
        have h0 : green_function c a = 0 :=
          le_antisymm (not_lt.1 hle) (green_function_nonneg c a)
        rw [h0, mul_zero, heq, h.green_extRay _ hs] at hGit
        linarith
      have haK : a ∉ K c := (green_function_pos_iff_not_mem_K c a).1 hGa
      obtain ⟨θ', s', hs', hEq⟩ := h.exists_extRay haK
      have hit : (fc c)^[n] a = extRay ψ (2 ^ n * θ') (2 ^ n * s') := by
        rw [← hEq]
        exact h.iterate_extRay θ' hs' n (2 ^ n * θ') 0 (by simp)
      obtain ⟨-, k, hk⟩ := (h.extRay_eq_iff (by positivity) hs).1 (hit.symm.trans heq)
      refine ⟨extRay ψ θ' '' Ioi 0, ⟨s', hs', hEq⟩,
        isPreconnected_Ioi.image _ (h.extRay_continuousOn θ'), ?_, ?_⟩
      · exact fun hb => h.not_isBounded_ray θ' one_pos
          (hb.subset (image_mono fun t ht => lt_of_lt_of_le one_pos (mem_Ici.1 ht)))
      · rintro _ ⟨t, ht, rfl⟩
        refine hnot _ (Or.inr ?_)
        rw [h.iterate_extRay θ' ht n (θ : ℝ) (-k) (by push_cast; linarith)]
        exact d.extRay_mem_Γ hθ (by have : (0:ℝ) < t := ht; positivity)

/-- A point outside a piece lies in an unbounded connected set disjoint from the piece. -/
lemma exists_unbounded_of_not_mem_piece (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet)
    {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (x : ℂ) {a : ℂ} (ha : a ∉ (d.toBase h hρ).piece n x) :
    ∃ S : Set ℂ, a ∈ S ∧ IsPreconnected S ∧ ¬ Bornology.IsBounded S ∧
      Disjoint S ((d.toBase h hρ).piece n x) := by
  set B := d.toBase h hρ with hB
  by_cases had : a ∈ B.domain n
  · -- `a` lies in another component `Q` of the domain
    set Q := B.piece n a with hQ
    have haQ : a ∈ Q := B.mem_piece_self had
    have hQo : IsOpen Q := B.isOpen_piece n a
    have hQP : Disjoint Q (B.piece n x) := by
      rw [Set.disjoint_left]
      intro y hyQ hyP
      apply ha
      have h1 : B.piece n y = B.piece n a := B.piece_eq_of_mem hyQ
      have h2 : B.piece n y = B.piece n x := B.piece_eq_of_mem hyP
      rw [← h2, h1]
      exact haQ
    have hQb : Bornology.IsBounded Q := by
      refine (isBounded_iff_forall_norm_le).2
        ⟨max (48 * (1 + ‖c‖)) (Real.exp (ρ / 2 ^ n) + 1), fun z hz => ?_⟩
      exact norm_le_of_green_le c
        (B.green_lt_of_mem_domain (B.piece_subset_domain n a hz)).le
    obtain ⟨b, hbcl, hbQ⟩ : ∃ b ∈ closure Q, b ∉ Q := by
      by_contra hcon
      push_neg at hcon
      have hclosed : IsClosed Q := isClosed_of_closure_subset hcon
      have huniv : Q = univ := IsClopen.eq_univ (s := Q) ⟨hclosed, hQo⟩ ⟨a, haQ⟩
      rw [huniv] at hQb
      exact NormedSpace.unbounded_univ ℂ ℂ hQb
    have hbD : b ∉ B.domain n := by
      intro hbD
      have hbmem : b ∈ B.piece n b := B.mem_piece_self hbD
      obtain ⟨y, hyb, hyQ⟩ := mem_closure_iff.1 hbcl _ (B.isOpen_piece n b) hbmem
      have h1 : B.piece n y = B.piece n b := B.piece_eq_of_mem hyb
      have h2 : B.piece n y = B.piece n a := B.piece_eq_of_mem hyQ
      apply hbQ
      show b ∈ B.piece n a
      rw [← h2, h1]
      exact hbmem
    obtain ⟨T, hbT, hTc, hTb, hTsub⟩ := d.exists_unbounded_of_not_mem_domain h hc hρ n hbD
    refine ⟨closure Q ∪ T, Or.inl (subset_closure haQ),
      IsPreconnected.union b hbcl hbT isPreconnected_connectedComponentIn.closure hTc,
      fun hb => hTb (hb.subset subset_union_right), ?_⟩
    rw [Set.disjoint_union_left]
    refine ⟨(hQP.symm.closure_right (B.isOpen_piece n x)).symm, ?_⟩
    exact Set.disjoint_left.2 fun z hzT hzP => hTsub hzT (B.piece_subset_domain n x hzP)
  · obtain ⟨S, haS, hSc, hSb, hSsub⟩ := d.exists_unbounded_of_not_mem_domain h hc hρ n had
    exact ⟨S, haS, hSc, hSb,
      Set.disjoint_left.2 fun z hzS hzP => hSsub hzS (B.piece_subset_domain n x hzP)⟩

end RayData

/-- **The puzzle pieces are simply connected** (stage S3, conditional route). For `c ∈ M`, an inverse
Böttcher coordinate `ψ`, a ray datum `d` at a fixed point (finitely many rational rays, permuted by
doubling, landing at `α`) and any `ρ > 0`: every loop in a piece `P_n(x)` of the puzzle has winding
number `0` around every point outside the piece. Equivalently, every point outside `P_n(x)` is joined
to `∞` by a connected set disjoint from `P_n(x)`; so `P_n(x)` carries holomorphic logarithms and
square roots of every non-vanishing function whose zeros lie outside it. -/
theorem puzzle_pieces_simply_connected {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (x : ℂ)
    (γ : C(𝕀, ℂ)) (hγ : ∀ t, γ t ∈ (d.toBase h hρ).piece n x) (hloop : γ 0 = γ 1) {a : ℂ}
    (ha : a ∉ (d.toBase h hρ).piece n x) : windingNumber γ a = 0 := by
  obtain ⟨S, haS, hSc, hSb, hSd⟩ := d.exists_unbounded_of_not_mem_piece h hc hρ n x ha
  exact windingNumber_eq_zero_of_not_isBounded γ hloop hSc hSb
    (fun z hz t hzt => Set.disjoint_left.1 hSd hz (hzt ▸ hγ t)) haS

end

end MLC.Quadratic
