import Mlc.Foundations.FWindBasic
import Mlc.Foundations.FRiemLog

/-!
# Disjoint invariant curves turn by the same amount

Let `η₁, η₂ : (-∞, 0] → ℂ \ {0}` be curves that tend to `0` at `-∞`, with `η_i(s - T) = a η_i(s)`, and let their images be disjoint. **Then continuous
logarithms of `η₁` and `η₂` change by the same number over one period** (`turn_eq_of_disjoint`).

Proof. Let `Λ(s, t)` be a continuous logarithm of `η₁(s) - η₂(t)` on a square. `Λ(s, t) - Λ(s - T, t - T)` is constant, as its exponential is `1/a`.
Far down the second curve it is the change of `log η₁`, far down the first curve the change of `log η₂` (`turn_eq`). No cyclic order and no Jordan
curve are used.
-/

open Complex Filter Topology Set Metric
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Foundations.Wind

/-- A continuous function on a connected set with a constant exponential is constant. -/
lemma eq_of_exp_eq_const {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsPreconnected A) {f : X → ℂ} (hf : ContinuousOn f A) {w : ℂ}
    (h : ∀ x ∈ A, exp (f x) = w) {x y : X} (hx : x ∈ A) (hy : y ∈ A) : f x = f y := by
  have : DiscreteTopology {u : ℂ | exp u = w} := by
    refine DiscreteTopology.of_forall_le_dist (r := 2 * π) (by positivity) fun u v huv => ?_
    by_contra hlt
    push Not at hlt
    refine huv (Subtype.ext (sub_eq_zero.1 (MLC.Foundations.Riem.eq_zero_of_exp_eq_one_of_norm_lt ?_ (by rwa [Subtype.dist_eq, dist_eq_norm] at hlt))))
    have hu : exp (u : ℂ) = w := u.2
    have hv : exp (v : ℂ) = w := v.2
    rw [Complex.exp_sub, hu, hv, div_self (hv ▸ Complex.exp_ne_zero _)]
  exact hA.constant_of_mapsTo (T := {u : ℂ | exp u = w}) ⟨this⟩ hf (fun x hx => h x hx) hx hy

/-- A continuous logarithm on the square `[-S, 0]²`. -/
lemma exists_log_on_square {H : ℝ → ℝ → ℂ} {S : ℝ} (hS : 0 < S) (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc (-S) 0 ×ˢ Icc (-S) 0))
    (h0 : ∀ s ∈ Icc (-S) 0, ∀ t ∈ Icc (-S) 0, H s t ≠ 0) :
    ∃ Λ : ℝ × ℝ → ℂ, ContinuousOn Λ (Icc (-S) 0 ×ˢ Icc (-S) 0) ∧ ∀ s ∈ Icc (-S) 0, ∀ t ∈ Icc (-S) 0, exp (Λ (s, t)) = H s t := by
  have hm : ∀ x : 𝕀, -(S * x) ∈ Icc (-S) 0 := fun x => ⟨by nlinarith [x.2.1, x.2.2], by nlinarith [x.2.1, x.2.2]⟩
  obtain ⟨L, hL⟩ := MLC.Foundations.Wind.exists_continuous_log_square
    ⟨fun x : 𝕀 × 𝕀 => H (-(S * x.1)) (-(S * x.2)), hH.comp_continuous (f := fun x : 𝕀 × 𝕀 => ((-(S * x.1) : ℝ), (-(S * x.2) : ℝ))) (by fun_prop)
      fun x => ⟨hm _, hm _⟩⟩ fun x => h0 _ (hm _) _ (hm _)
  have hinv : ∀ s ∈ Icc (-S) 0, -(S * (projIcc (0 : ℝ) 1 zero_le_one (-s / S) : ℝ)) = s := fun s hs => by
    rw [projIcc_of_mem zero_le_one (⟨div_nonneg (by linarith [hs.2]) hS.le, (div_le_one hS).2 (by linarith [hs.1])⟩ : -s / S ∈ Icc (0 : ℝ) 1)]
    simp only; field_simp
  refine ⟨fun p => L (projIcc 0 1 zero_le_one (-p.1 / S), projIcc 0 1 zero_le_one (-p.2 / S)), ?_, fun s hs t ht => ?_⟩
  · exact (L.continuous.comp ((continuous_projIcc.comp (by fun_prop)).prodMk (continuous_projIcc.comp (by fun_prop)))).continuousOn
  · simp only [hL, ContinuousMap.coe_mk, hinv s hs, hinv t ht]

/-- One curve against the other: far down the second curve, the logarithm of the difference turns like the first curve. -/
lemma turn_eq {η₁ η₂ ζ : ℝ → ℂ} {a : ℂ} {T S t₀ : ℝ} (hT : 0 < T) (hTt : t₀ ≤ 0) (hSt : -S ≤ t₀ - T)
    (h2 : ContinuousOn η₂ (Iic 0)) (h10 : ∀ s ≤ 0, η₁ s ≠ 0) (ha : a ≠ 0)
    (hi1 : ∀ s ≤ 0, η₁ (s - T) = a * η₁ s) (hi2 : ∀ s ≤ 0, η₂ (s - T) = a * η₂ s) (hζ : ContinuousOn ζ (Iic 0)) (hζe : ∀ s ≤ 0, exp (ζ s) = η₁ s)
    (hsmall : ∀ s ∈ Icc (-T) 0, ∀ t ∈ Icc (t₀ - T) t₀, ‖η₂ t / η₁ s‖ < 1) {Λ : ℝ × ℝ → ℂ} (hΛ : ContinuousOn Λ (Icc (-S) 0 ×ˢ Icc (-S) 0)) {e : ℂ}
    (hΛe : ∀ s ∈ Icc (-S) 0, ∀ t ∈ Icc (-S) 0, exp (Λ (s, t)) = e * (η₁ s - η₂ t)) :
    Λ (0, t₀) - Λ (-T, t₀ - T) = ζ 0 - ζ (-T) := by
  set A : Set (ℝ × ℝ) := Icc (-T) 0 ×ˢ Icc (t₀ - T) t₀ with hA
  have hAc : IsPreconnected A := isPreconnected_Icc.prod isPreconnected_Icc
  have h1 : ContinuousOn η₁ (Iic 0) := hζ.cexp.congr fun s hs => (hζe s hs).symm
  have hs0 : ∀ p ∈ A, p.1 ≤ 0 ∧ p.2 ≤ 0 := fun p hp => ⟨hp.1.2, hp.2.2.trans hTt⟩
  have hsl : ∀ p ∈ A, 1 - η₂ p.2 / η₁ p.1 ∈ slitPlane := fun p hp => by
    refine Or.inl ?_
    have := (Complex.re_le_norm (η₂ p.2 / η₁ p.1)).trans_lt (hsmall p.1 hp.1 p.2 hp.2)
    simp only [sub_re, one_re]; linarith
  have hc : ContinuousOn (fun p : ℝ × ℝ => Λ p - ζ p.1 - log (1 - η₂ p.2 / η₁ p.1)) A := by
    refine (((hΛ.mono fun p (hp : p ∈ A) => ⟨⟨by linarith [hp.1.1], hp.1.2⟩, ⟨by linarith [hp.2.1], (hs0 p hp).2⟩⟩)).sub
      (hζ.comp continuousOn_fst fun p hp => (hs0 p hp).1)).sub (ContinuousOn.clog ?_ hsl)
    exact continuousOn_const.sub ((h2.comp continuousOn_snd fun p hp => (hs0 p hp).2).div
      (h1.comp continuousOn_fst fun p hp => (hs0 p hp).1) fun p hp => h10 _ (hs0 p hp).1)
  have hval : ∀ p ∈ A, exp (Λ p - ζ p.1 - log (1 - η₂ p.2 / η₁ p.1)) = e := fun p hp => by
    have h3 := h10 _ (hs0 p hp).1
    have h4 := slitPlane_ne_zero (hsl p hp)
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log h4, hζe _ (hs0 p hp).1,
      hΛe p.1 ⟨by linarith [hp.1.1], hp.1.2⟩ p.2 ⟨by linarith [hp.2.1], (hs0 p hp).2⟩, div_div, div_eq_iff (mul_ne_zero h3 h4)]
    field_simp
  have h5 := eq_of_exp_eq_const hAc hc hval (x := (0, t₀)) (y := (-T, t₀ - T)) ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩
    ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
  have h6 : η₂ (t₀ - T) / η₁ (-T) = η₂ t₀ / η₁ 0 := by
    rw [hi2 t₀ hTt, show -T = 0 - T by ring, hi1 0 le_rfl, mul_div_mul_left _ _ ha]
  simp only [h6] at h5
  linear_combination h5

/-- **Disjoint invariant curves turn by the same amount.** -/
theorem turn_eq_of_disjoint {η₁ η₂ ζ₁ ζ₂ : ℝ → ℂ} {a : ℂ} {T : ℝ} (hT : 0 < T) (ha : a ≠ 0)
    (hi1 : ∀ s ≤ 0, η₁ (s - T) = a * η₁ s) (hi2 : ∀ s ≤ 0, η₂ (s - T) = a * η₂ s)
    (hζ1 : ContinuousOn ζ₁ (Iic 0)) (hζ2 : ContinuousOn ζ₂ (Iic 0)) (he1 : ∀ s ≤ 0, exp (ζ₁ s) = η₁ s) (he2 : ∀ s ≤ 0, exp (ζ₂ s) = η₂ s)
    (hl1 : Tendsto η₁ atBot (𝓝 0)) (hl2 : Tendsto η₂ atBot (𝓝 0)) (hd : ∀ s ≤ 0, ∀ t ≤ 0, η₁ s ≠ η₂ t) :
    ζ₁ 0 - ζ₁ (-T) = ζ₂ 0 - ζ₂ (-T) := by
  have h1 : ContinuousOn η₁ (Iic 0) := hζ1.cexp.congr fun s hs => (he1 s hs).symm
  have h2 : ContinuousOn η₂ (Iic 0) := hζ2.cexp.congr fun s hs => (he2 s hs).symm
  have h10 : ∀ s ≤ 0, η₁ s ≠ 0 := fun s hs => he1 s hs ▸ Complex.exp_ne_zero _
  have h20 : ∀ s ≤ 0, η₂ s ≠ 0 := fun s hs => he2 s hs ▸ Complex.exp_ne_zero _
  -- a level below which one curve is smaller than a period of the other
  have key : ∀ {f g : ℝ → ℂ}, ContinuousOn f (Iic 0) → (∀ s ≤ 0, f s ≠ 0) → Tendsto g atBot (𝓝 0) →
      ∃ B : ℝ, ∀ t ≤ B, ∀ s ∈ Icc (-T) 0, ‖g t / f s‖ < 1 := by
    intro f g hf hf0 hg
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, by constructor <;> linarith⟩ (hf.norm.mono fun s (hs : s ∈ Icc (-T) 0) => hs.2)
    have hpos : 0 < ‖f s₀‖ := norm_pos_iff.2 (hf0 _ hs₀.2)
    obtain ⟨B, hB⟩ := eventually_atBot.1 ((tendsto_zero_iff_norm_tendsto_zero.1 hg).eventually_lt_const hpos)
    refine ⟨B, fun t ht s hs => ?_⟩
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hf0 _ hs.2))]
    exact (hB t ht).trans_le (hmin hs)
  obtain ⟨B₁, hB₁⟩ := key h1 h10 hl2
  obtain ⟨B₂, hB₂⟩ := key h2 h20 hl1
  set t₀ := min 0 (min B₁ B₂) with ht₀
  have ht0 : t₀ ≤ 0 := min_le_left _ _
  have htB1 : t₀ ≤ B₁ := (min_le_right _ _).trans (min_le_left _ _)
  have htB2 : t₀ ≤ B₂ := (min_le_right _ _).trans (min_le_right _ _)
  set S := T - t₀ with hS
  obtain ⟨Λ, hΛc, hΛ⟩ := exists_log_on_square (H := fun s t => η₁ s - η₂ t) (S := S) (by linarith)
    ((h1.comp continuousOn_fst fun p (hp : p ∈ Icc (-S) 0 ×ˢ Icc (-S) 0) => hp.1.2).sub (h2.comp continuousOn_snd fun p (hp : p ∈ Icc (-S) 0 ×ˢ Icc (-S) 0) => hp.2.2)) fun s hs t ht => sub_ne_zero.2 (hd s hs.2 t ht.2)
  have e1 := turn_eq hT ht0 (by linarith) h2 h10 ha hi1 hi2 hζ1 he1 (fun s hs t ht => hB₁ t (ht.2.trans htB1) s hs) hΛc (e := 1)
    fun s hs t ht => by rw [hΛ s hs t ht, one_mul]
  have e2 := turn_eq (Λ := fun p => Λ (p.2, p.1)) hT ht0 (by linarith) h1 h20 ha hi2 hi1 hζ2 he2
    (fun s hs t ht => hB₂ t (ht.2.trans htB2) s hs) (hΛc.comp (f := fun p : ℝ × ℝ => (p.2, p.1)) (by fun_prop) fun p hp => ⟨hp.2, hp.1⟩) (e := -1)
    fun s hs t ht => by rw [hΛ t ht s hs]; ring
  -- the change over one period of both curves is constant
  have hq : IsPreconnected (Icc t₀ 0 ×ˢ Icc t₀ 0) := isPreconnected_Icc.prod isPreconnected_Icc
  have hcst := eq_of_exp_eq_const (w := a⁻¹) hq (f := fun p : ℝ × ℝ => Λ p - Λ (p.1 - T, p.2 - T))
    ((hΛc.mono fun p (hp : p ∈ Icc t₀ 0 ×ˢ Icc t₀ 0) => ⟨⟨by linarith [hp.1.1], hp.1.2⟩, ⟨by linarith [hp.2.1], hp.2.2⟩⟩).sub
      (hΛc.comp (f := fun p : ℝ × ℝ => (p.1 - T, p.2 - T)) (by fun_prop) fun p (hp : p ∈ Icc t₀ 0 ×ˢ Icc t₀ 0) => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩))
    (fun p hp => by
      have h3 : η₁ p.1 - η₂ p.2 ≠ 0 := sub_ne_zero.2 (hd _ hp.1.2 _ hp.2.2)
      rw [Complex.exp_sub, hΛ p.1 ⟨by linarith [hp.1.1], hp.1.2⟩ p.2 ⟨by linarith [hp.2.1], hp.2.2⟩,
        hΛ (p.1 - T) ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ (p.2 - T) ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩,
        hi1 _ hp.1.2, hi2 _ hp.2.2, ← mul_sub]
      field_simp) (x := (0, t₀)) (y := (t₀, 0)) ⟨⟨ht0, le_rfl⟩, ⟨le_rfl, ht0⟩⟩ ⟨⟨le_rfl, ht0⟩, ⟨ht0, le_rfl⟩⟩
  simp only [zero_sub] at hcst
  rw [← e1, ← e2]; exact hcst

end MLC.Foundations.Wind
