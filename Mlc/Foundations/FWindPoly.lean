import Mlc.Foundations.FWindProps
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The argument principle and Rouché's theorem for polynomials; the fundamental theorem of algebra

For a polynomial `p` and a circle `t ↦ c + R e^{2πit}` (`R > 0`) on which `p` has no zero:

* `windingNumber_polyLoop` (**argument principle**): the winding number of `p ∘ circle` around `0`
  is the number of roots of `p` in the open disc `|z - c| < R`, counted with multiplicity
  (`p.roots` is the multiset of roots, root `a` occurring `rootMultiplicity a p` times,
  `Polynomial.count_roots`), and `card_roots_filter_eq_sum_rootMultiplicity` rewrites it as a sum
  of multiplicities;
* `rouche_polynomial` (**Rouché's theorem**): if `|p - q| < |q|` on the circle, `p` and `q` have
  the same number of roots in the disc;
* `windingNumber_polyLoop_eq_natDegree`: on large circles centred at `0` the winding is the
  degree;
* `exists_root_of_winding` (**fundamental theorem of algebra**), proved from winding numbers only
  (a nonvanishing polynomial would make `p ∘ circle` null-homotopic, of winding `0`, while on large
  circles the winding is the degree); `exists_root_of_winding_eq_mathlib` compares it with
  Mathlib's `Complex.exists_root`.

The argument principle uses the factorization `p = a ∏ (X - r)` over the roots (Mathlib) and
additivity of winding numbers under products (`FWindProps`).
-/

open Complex Set Topology Metric Polynomial
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

/-- The loop `t ↦ p(c + R e^{2πit})`. -/
def polyLoop (p : ℂ[X]) (c : ℂ) (R : ℝ) : C(𝕀, ℂ) :=
  ⟨fun t => p.eval (circleLoop c R 1 t), by fun_prop⟩

@[simp] theorem polyLoop_apply (p : ℂ[X]) (c : ℂ) (R : ℝ) (t : 𝕀) :
    polyLoop p c R t = p.eval (circleLoop c R 1 t) := rfl

theorem polyLoop_closed (p : ℂ[X]) (c : ℂ) (R : ℝ) : polyLoop p c R 0 = polyLoop p c R 1 := by
  simp [circleLoop_zero, circleLoop_one]

/-- Winding number of a constant multiple of a product of loops `γ - r`, `r` in a multiset. -/
theorem windingNumber_mul_prod (γ : C(𝕀, ℂ)) (hloop : γ 0 = γ 1) {k : ℂ} (hk : k ≠ 0)
    (s : Multiset ℂ) (hs : ∀ r ∈ s, ∀ t, γ t ≠ r) (F : C(𝕀, ℂ))
    (hF : ∀ t, F t = k * (s.map fun r => γ t - r).prod) :
    windingNumber F 0 = (s.map fun r => windingNumber γ r).sum := by
  induction s using Multiset.induction_on generalizing F with
  | empty =>
    have : F = ContinuousMap.const 𝕀 k := by ext t; simp [hF t]
    simp [this]
  | cons a s ih =>
    have ha : ∀ t, γ t - a ≠ 0 := fun t => sub_ne_zero.mpr (hs a (Multiset.mem_cons_self a s) t)
    let G : C(𝕀, ℂ) := ⟨fun t => F t / (γ t - a), F.continuous.div (by fun_prop) ha⟩
    have hG : ∀ t, G t = k * (s.map fun r => γ t - r).prod := fun t => by
      change F t / (γ t - a) = _
      rw [hF t, div_eq_iff (ha t), Multiset.map_cons, Multiset.prod_cons]; ring
    have hprod_ne : ∀ t, (s.map fun r => γ t - r).prod ≠ 0 := fun t => by
      refine Multiset.prod_ne_zero (fun h => ?_)
      obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp h
      exact hs r (Multiset.mem_cons_of_mem hr) t (sub_eq_zero.mp hr0)
    have hG0 : ∀ t, G t ≠ 0 := fun t => by rw [hG t]; exact mul_ne_zero hk (hprod_ne t)
    have hFGa : ∀ t, F t = (subConst γ a) t * G t := fun t => by
      simp only [subConst_apply]; change F t = (γ t - a) * (F t / (γ t - a))
      field_simp [ha t]
    rw [windingNumber_mul hFGa ha hG0 (by simp [hloop]) (by
        change F 0 / (γ 0 - a) = F 1 / (γ 1 - a)
        rw [hF 0, hF 1, hloop]),
      ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr)) G hG,
      windingNumber_congr (γ := subConst γ a) (z := 0) (γ' := γ) (z' := a) (fun t => by simp),
      Multiset.map_cons, Multiset.sum_cons]

theorem eval_eq_leadingCoeff_mul_prod (p : ℂ[X]) (z : ℂ) :
    p.eval z = p.leadingCoeff * (p.roots.map fun r => z - r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p)
    (IsAlgClosed.card_roots_eq_natDegree (k := ℂ))]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  congr 1
  refine congrArg Multiset.prod (Multiset.map_congr rfl (fun r _ => ?_))
  simp

/-- **Argument principle for polynomials along an arbitrary loop**: if the loop `γ` avoids the
roots of `p ≠ 0`, the winding number of `p ∘ γ` around `0` is the sum over the roots `r` of `p`
(with multiplicity) of the winding numbers of `γ` around `r`. For `w ∈ ℂ`, applied to `p - w`, it
counts the solutions of `p z = w` weighted by the winding of `γ` around them (the degree of
`p` over a domain bounded by `γ`). -/
theorem windingNumber_poly_comp {p : ℂ[X]} (hp : p ≠ 0) (γ : C(𝕀, ℂ)) (hloop : γ 0 = γ 1)
    (hγ : ∀ t, p.eval (γ t) ≠ 0) (F : C(𝕀, ℂ)) (hF : ∀ t, F t = p.eval (γ t)) :
    windingNumber F 0 = (p.roots.map fun r => windingNumber γ r).sum :=
  windingNumber_mul_prod γ hloop (leadingCoeff_ne_zero.mpr hp) p.roots
    (fun r hr t h => hγ t (by rw [h]; exact (mem_roots hp).mp hr)) F
    (fun t => by rw [hF t, eval_eq_leadingCoeff_mul_prod])

/-- **Argument principle for polynomials**: the winding number of `t ↦ p(c + R e^{2πit})` around
`0` is the number of roots of `p` (with multiplicity) in the open disc `|z - c| < R`. -/
theorem windingNumber_polyLoop {p : ℂ[X]} (hp : p ≠ 0) (c : ℂ) {R : ℝ}
    (hR : ∀ z ∈ sphere c |R|, p.eval z ≠ 0) :
    windingNumber (polyLoop p c R) 0 = (p.roots.filter fun z => ‖z - c‖ < |R|).card := by
  have hon : ∀ r ∈ p.roots, ‖r - c‖ ≠ |R| := fun r hr h => by
    refine hR r (by rw [mem_sphere, dist_eq_norm, h]) ?_
    exact (mem_roots hp).mp hr
  have hs : ∀ r ∈ p.roots, ∀ t, circleLoop c R 1 t ≠ r := fun r hr t h => by
    have := norm_circleLoop_sub c R 1 t
    rw [h] at this; exact hon r hr this
  rw [windingNumber_mul_prod (circleLoop c R 1) (by rw [circleLoop_zero, circleLoop_one])
    (leadingCoeff_ne_zero.mpr hp) p.roots hs (polyLoop p c R)
    (fun t => eval_eq_leadingCoeff_mul_prod p _)]
  have key : ∀ (s : Multiset ℂ), (∀ r ∈ s, ‖r - c‖ ≠ |R|) →
      (s.map fun r => windingNumber (circleLoop c R 1) r).sum =
        ((s.filter fun z => ‖z - c‖ < |R|).card : ℤ) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons,
        ih (fun r hr => h r (Multiset.mem_cons_of_mem hr))]
      by_cases ha : ‖a - c‖ < |R|
      · rw [if_pos ha, windingNumber_circleLoop_of_lt c 1 ha]; simp; ring
      · have ha' : |R| < ‖a - c‖ :=
          lt_of_le_of_ne (not_lt.mp ha) (Ne.symm (h a (Multiset.mem_cons_self a s)))
        rw [if_neg ha, windingNumber_circleLoop_of_gt c 1 ha']; simp
  exact key _ hon

/-- The number of roots in a set, counted with multiplicity, as a sum of root multiplicities. -/
theorem card_roots_filter_eq_sum_rootMultiplicity (p : ℂ[X]) (P : ℂ → Prop) [DecidablePred P] :
    (p.roots.filter P).card = ∑ z ∈ p.roots.toFinset.filter P, p.rootMultiplicity z := by
  classical
  rw [← Multiset.toFinset_sum_count_eq (p.roots.filter P), Multiset.toFinset_filter]
  refine Finset.sum_congr rfl (fun z hz => ?_)
  rw [Multiset.count_filter_of_pos (Finset.mem_filter.mp hz).2, count_roots]

/-- **Rouché's theorem for polynomials**: if `|p - q| < |q|` on the circle `|z - c| = R`, then
`p` and `q` have the same number of roots, counted with multiplicity, in the disc `|z - c| < R`. -/
theorem rouche_polynomial {p q : ℂ[X]} (c : ℂ) {R : ℝ}
    (h : ∀ z ∈ sphere c |R|, ‖p.eval z - q.eval z‖ < ‖q.eval z‖) :
    (p.roots.filter fun z => ‖z - c‖ < |R|).card =
      (q.roots.filter fun z => ‖z - c‖ < |R|).card := by
  have hq : ∀ z ∈ sphere c |R|, q.eval z ≠ 0 := fun z hz h0 => by
    have := h z hz; rw [h0, norm_zero] at this; exact (norm_nonneg _).not_gt this
  have hp : ∀ z ∈ sphere c |R|, p.eval z ≠ 0 := fun z hz h0 => by
    have := h z hz; rw [h0, zero_sub, norm_neg] at this; exact lt_irrefl _ this
  have hmem : ∀ t, circleLoop c R 1 t ∈ sphere c |R| := fun t => by
    rw [mem_sphere, dist_eq_norm, norm_circleLoop_sub]
  by_cases hR : R = 0
  · subst hR; simp [abs_zero, (norm_nonneg _).not_gt]
  have hp0 : p ≠ 0 := fun h0 => hp _ (hmem 0) (by simp [h0])
  have hq0 : q ≠ 0 := fun h0 => hq _ (hmem 0) (by simp [h0])
  have := windingNumber_eq_of_leash (polyLoop p c R) (polyLoop q c R) 0 (polyLoop_closed ..)
    (polyLoop_closed ..) (fun t => by simpa using h _ (hmem t))
  rw [windingNumber_polyLoop hp0 c hp, windingNumber_polyLoop hq0 c hq] at this
  exact_mod_cast this

/-! ## The fundamental theorem of algebra from winding numbers -/

theorem norm_eval_sub_leading_le (p : ℂ[X]) (hn : 1 ≤ p.natDegree) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖p.eval z - p.leadingCoeff * z ^ p.natDegree‖ ≤
      (∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) * ‖z‖ ^ (p.natDegree - 1) := by
  rw [eval_eq_sum_range, Finset.sum_range_succ, leadingCoeff, add_sub_cancel_right,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow]
  gcongr
  · exact hz
  · have := Finset.mem_range.mp hi; omega

/-- The winding number of `t ↦ a (R e^{2πit})^n` around `0` is `n`. -/
theorem windingNumber_monomial {a : ℂ} (ha : a ≠ 0) {R : ℝ} (hR : R ≠ 0) (n : ℕ)
    (γ : C(𝕀, ℂ)) (hγ : ∀ t, γ t = a * circleLoop 0 R 1 t ^ n) : windingNumber γ 0 = n := by
  have hRn : a * (R : ℂ) ^ n ≠ 0 := mul_ne_zero ha (pow_ne_zero _ (by exact_mod_cast hR))
  refine windingNumber_eq_of_lift γ 0 (L := fun t => log (a * (R : ℂ) ^ n) +
    (2 * π * n * t : ℝ) * I) (by fun_prop) (fun t => ?_) n ?_
  · rw [exp_add, exp_log hRn, hγ t, sub_zero, circleLoop_apply, zero_add, mul_pow, ← exp_nat_mul]
    push_cast; ring_nf
  · simp only [Set.Icc.coe_one, Set.Icc.coe_zero]; push_cast; ring

/-- On large circles centred at `0`, the winding number of `p ∘ circle` is the degree of `p`. -/
theorem windingNumber_polyLoop_eq_natDegree (p : ℂ[X]) (hn : 1 ≤ p.natDegree) :
    ∃ R₀ > 0, ∀ R ≥ R₀, windingNumber (polyLoop p 0 R) 0 = p.natDegree := by
  have hp : p ≠ 0 := by rintro rfl; simp at hn
  have ha : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  set S := ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨max 1 (S / ‖p.leadingCoeff‖) + 1, by positivity, fun R hR => ?_⟩
  have hR1 : 1 ≤ R := by linarith [le_max_left 1 (S / ‖p.leadingCoeff‖)]
  have hRS : S < ‖p.leadingCoeff‖ * R := by
    have := le_max_right 1 (S / ‖p.leadingCoeff‖)
    rw [div_le_iff₀ ha] at this; nlinarith
  let γ : C(𝕀, ℂ) := ⟨fun t => p.leadingCoeff * circleLoop 0 R 1 t ^ p.natDegree, by fun_prop⟩
  have hnorm : ∀ t, ‖circleLoop 0 R 1 t‖ = R := fun t => by
    have := norm_circleLoop_sub 0 R 1 t
    rwa [sub_zero, abs_of_pos (by linarith)] at this
  rw [windingNumber_eq_of_leash (polyLoop p 0 R) γ 0 (polyLoop_closed ..)
    (by simp [γ, circleLoop_zero, circleLoop_one]) (fun t => ?_)]
  · exact windingNumber_monomial (leadingCoeff_ne_zero.mpr hp) (by linarith) _ γ (fun t => rfl)
  · rw [polyLoop_apply, sub_zero]
    change ‖p.eval _ - p.leadingCoeff * _‖ < ‖p.leadingCoeff * _‖
    refine (norm_eval_sub_leading_le p hn (by rw [hnorm]; exact hR1)).trans_lt ?_
    rw [norm_mul, norm_pow, hnorm]
    have hpow : R ^ p.natDegree = R * R ^ (p.natDegree - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow]
    have : 0 < R ^ (p.natDegree - 1) := by positivity
    nlinarith

/-- **Fundamental theorem of algebra**, proved with winding numbers: a complex polynomial of
degree `≥ 1` has a root. -/
theorem exists_root_of_winding {p : ℂ[X]} (hn : 1 ≤ p.natDegree) : ∃ z, p.eval z = 0 := by
  by_contra hno
  push_neg at hno
  obtain ⟨R₀, hR₀, hwind⟩ := windingNumber_polyLoop_eq_natDegree p hn
  let H : C(𝕀 × 𝕀, ℂ) := ⟨fun x => p.eval ((x.2 : ℂ) * circleLoop 0 R₀ 1 x.1), by fun_prop⟩
  have := windingNumber_eq_of_homotopy H (z := 0) (fun x => hno _)
    (fun s => by simp [H, circleLoop_zero, circleLoop_one])
    (γ₀ := ContinuousMap.const 𝕀 (p.eval 0)) (γ₁ := polyLoop p 0 R₀)
    (fun t => by simp [H]) (fun t => by simp [H])
  rw [windingNumber_const, hwind R₀ le_rfl] at this
  omega

/-- Comparison with Mathlib: the winding-number proof `exists_root_of_winding` and Mathlib's
`Complex.exists_root` (proved with Liouville's theorem) state the same fact; each implies the
other's form. -/
theorem exists_root_of_winding_eq_mathlib (p : ℂ[X]) :
    (1 ≤ p.natDegree → ∃ z, p.eval z = 0) ↔ (0 < p.degree → ∃ z, IsRoot p z) := by
  constructor
  · intro _ hd
    exact exists_root_of_winding (natDegree_pos_iff_degree_pos.mpr hd)
  · intro h hn
    exact h (natDegree_pos_iff_degree_pos.mp hn)

end MLC.Foundations.Wind
