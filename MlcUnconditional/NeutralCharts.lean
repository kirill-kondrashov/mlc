import MLC.RenRedB
import MLC.MilSD
import MlcUnconditional.Transversality

/-!
# The parameter as a function of the multiplier near a neutral cycle

**`exists_chart`**: let `z² + c` have a cycle of period `p` with multiplier `l`, `|l| = 1`, `l ≠ 1`. Then there is an injective holomorphic function `Ψ` on a disc about `l` with `Ψ l = c`, such that `z² + Ψ y` has a cycle of period `p` with multiplier `y`. This is a fact of Douady and Hubbard. The radius
depends on the cycle. The external project has it with a radius that does not depend on the period (`Quad.prop_9_2`, after Jaswal's preprint on nearly neutral cycles); the proof here uses `Transversality.lean` in place of that preprint. Only definitions of the external project (`f`, `Cycle`) are used.

The proof: the map `(c, z) ↦ (multiplier along p steps, f_c^p(z) - z)` is invertible near the point of the cycle, because `∑ r_k ≠ 0`.
-/

open Set Metric Filter Topology Complex Function
open MLC.Quad MLC.SatRoot

namespace MLC.Neutral

/-- The iterates as functions of the parameter and the point. -/
def it : ℕ → ℂ × ℂ → ℂ
  | 0, x => x.2
  | n + 1, x => it n x ^ 2 + x.1

lemma it_eq (n : ℕ) (x : ℂ × ℂ) : it n x = (f x.1)^[n] x.2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ← ih]; rfl

lemma contDiff_it (n : ℕ) : ContDiff ℂ 1 (it n) := by
  induction n with
  | zero => exact contDiff_snd
  | succ n ih => exact (ih.pow 2).add contDiff_fst

/-- The multiplier along `p` steps. -/
def mu (p : ℕ) (x : ℂ × ℂ) : ℂ := ∏ j ∈ Finset.range p, 2 * it j x

lemma contDiff_mu (p : ℕ) : ContDiff ℂ 1 (mu p) := contDiff_prod fun j _ => contDiff_const.mul (contDiff_it j)

/-- The map that is inverted. -/
def Phi (p : ℕ) (x : ℂ × ℂ) : ℂ × ℂ := (mu p x, it p x - x.2)

lemma contDiff_Phi (p : ℕ) : ContDiff ℂ 1 (Phi p) := (contDiff_mu p).prodMk ((contDiff_it p).sub contDiff_snd)

/-- The derivative of the iterates in a direction. -/
lemma fderiv_it_succ (n : ℕ) (x v : ℂ × ℂ) : fderiv ℂ (it (n + 1)) x v = 2 * it n x * fderiv ℂ (it n) x v + v.1 := by
  have h1 : HasFDerivAt (it n) (fderiv ℂ (it n) x) x := ((contDiff_it n).differentiable one_ne_zero x).hasFDerivAt
  have h2 : HasFDerivAt (it (n + 1)) ((2 * it n x) • fderiv ℂ (it n) x + ContinuousLinearMap.fst ℂ ℂ ℂ) x := by
    have h3 : HasFDerivAt (fun x => it n x * it n x + x.1) (it n x • fderiv ℂ (it n) x + it n x • fderiv ℂ (it n) x + ContinuousLinearMap.fst ℂ ℂ ℂ) x := (h1.mul h1).add hasFDerivAt_fst
    have h4 : it (n + 1) = fun x => it n x * it n x + x.1 := by funext x; show it n x ^ 2 + x.1 = _; rw [sq]
    rw [h4]
    refine h3.congr_fderiv ?_
    congr 1
    rw [two_mul]
    exact (add_smul (it n x) (it n x) (fderiv ℂ (it n) x)).symm
  rw [h2.fderiv]; simp

lemma fderiv_it_zero (x v : ℂ × ℂ) : fderiv ℂ (it 0) x v = v.2 := by
  have h2 : HasFDerivAt (it 0) (ContinuousLinearMap.snd ℂ ℂ ℂ) x := hasFDerivAt_snd
  rw [h2.fderiv]; rfl

lemma fderiv_mu {p : ℕ} {x : ℂ × ℂ} (h0 : ∀ j < p, it j x ≠ 0) (v : ℂ × ℂ) : fderiv ℂ (mu p) x v = mu p x * ∑ j ∈ Finset.range p, fderiv ℂ (it j) x v / it j x := by
  induction p with
  | zero =>
    have : mu 0 = fun _ => 1 := by funext x; simp [mu]
    rw [this]; simp
  | succ p ih =>
    have h1 : HasFDerivAt (mu p) (fderiv ℂ (mu p) x) x := ((contDiff_mu p).differentiable one_ne_zero x).hasFDerivAt
    have h2 : HasFDerivAt (it p) (fderiv ℂ (it p) x) x := ((contDiff_it p).differentiable one_ne_zero x).hasFDerivAt
    have h3 : mu (p + 1) = fun x => mu p x * (2 * it p x) := by funext x; exact Finset.prod_range_succ _ _
    have h4 : HasFDerivAt (mu (p + 1)) (mu p x • ((2 : ℂ) • fderiv ℂ (it p) x) + (2 * it p x) • fderiv ℂ (mu p) x) x := by rw [h3]; exact h1.mul (h2.const_mul 2)
    rw [h4.fderiv, Finset.sum_range_succ, h3]
    have h5 := ih fun j hj => h0 j (hj.trans (Nat.lt_succ_self p))
    have h6 := h0 p (Nat.lt_succ_self p)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h5]
    field_simp; ring

variable {c l : ℂ} {p : ℕ} [NeZero p]

lemma it_cycle (B : Cycle c p) (j : ℕ) : it j (c, B.b 0) = B.b j := by
  rw [it_eq, B.iterate_b, zero_add]

lemma mu_cycle (B : Cycle c p) : mu p (c, B.b 0) = B.mult := by
  unfold mu Cycle.mult
  refine Finset.prod_bij (fun i _ => (i : ZMod p)) (fun _ _ => Finset.mem_univ _) (fun i hi j hj h => ?_) (fun k _ => ⟨k.val, Finset.mem_range.2 (ZMod.val_lt k), ZMod.natCast_zmod_val k⟩) fun j _ => by rw [it_cycle]
  have h2 := congrArg ZMod.val h
  rwa [ZMod.val_cast_of_lt (Finset.mem_range.1 hi), ZMod.val_cast_of_lt (Finset.mem_range.1 hj)] at h2

/-- A sum over `range p` as a sum over `ZMod p`. -/
lemma sum_range_eq (g : ZMod p → ℂ) : ∑ j ∈ Finset.range p, g (j : ZMod p) = ∑ k, g k := by
  refine Finset.sum_bij (fun i _ => (i : ZMod p)) (fun _ _ => Finset.mem_univ _) (fun i hi j hj h => ?_) (fun k _ => ⟨k.val, Finset.mem_range.2 (ZMod.val_lt k), ZMod.natCast_zmod_val k⟩) fun j _ => rfl
  have h2 := congrArg ZMod.val h
  rwa [ZMod.val_cast_of_lt (Finset.mem_range.1 hi), ZMod.val_cast_of_lt (Finset.mem_range.1 hj)] at h2

/-- The solution of the recurrence of `Transversality.lean` exists if the multiplier is not `1`. -/
lemma exists_r (B : Cycle c p) (h1 : B.mult ≠ 1) (h0 : ∀ k, B.b k ≠ 0) : ∃ r : ZMod p → ℂ, ∀ k, r (k + 1) = r k / (2 * B.b k) - 1 / (2 * B.b k ^ 2) := by
  let F : ZMod p → ℂ → ℂ := fun k x => x / (2 * B.b k) - 1 / (2 * B.b k ^ 2)
  let y : ℂ → ℕ → ℂ := fun x₀ n => Nat.rec x₀ (fun n x => F n x) n
  have hy : ∀ x₀ n, y x₀ n = x₀ / (∏ j ∈ Finset.range n, 2 * B.b (j : ZMod p)) + y 0 n := fun x₀ n => by
    induction n with
    | zero => simp [y]
    | succ n ih =>
      have e1 : y x₀ (n + 1) = y x₀ n / (2 * B.b n) - 1 / (2 * B.b n ^ 2) := rfl
      have e2 : y 0 (n + 1) = y 0 n / (2 * B.b n) - 1 / (2 * B.b n ^ 2) := rfl
      rw [e1, e2, ih, Finset.prod_range_succ, add_div, div_div]; ring
  have hm : ∏ j ∈ Finset.range p, 2 * B.b (j : ZMod p) = B.mult := by
    rw [← mu_cycle B]; exact Finset.prod_congr rfl fun j _ => by rw [it_cycle]
  have hm0 : B.mult ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => mul_ne_zero two_ne_zero (h0 k)
  have h2 : 1 - 1 / B.mult ≠ 0 := by
    rw [Ne, sub_eq_zero, eq_comm, div_eq_one_iff_eq hm0]; exact fun h => h1 h.symm
  obtain ⟨r, -, hr⟩ := exists_cyclic F (y 0 p / (1 - 1 / B.mult)) (by
    show y (y 0 p / (1 - 1 / B.mult)) p = _
    rw [hy, hm]; field_simp; ring)
  exact ⟨r, hr⟩

/-- **The derivative is injective.** -/
lemma fderiv_Phi_injective (B : Cycle c p) (h1 : ‖B.mult‖ = 1) (h2 : B.mult ≠ 1) {v : ℂ × ℂ} (h : fderiv ℂ (Phi p) (c, B.b 0) v = 0) : v = 0 := by
  have hm0 : B.mult ≠ 0 := fun h => by rw [h, norm_zero] at h1; exact zero_ne_one h1
  have h0 : ∀ k, B.b k ≠ 0 := fun k hk => hm0 (Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, mul_zero]))
  set x : ℂ × ℂ := (c, B.b 0) with hx
  have hd : fderiv ℂ (Phi p) x v = (fderiv ℂ (mu p) x v, fderiv ℂ (it p) x v - v.2) := by
    have a1 : HasFDerivAt (mu p) (fderiv ℂ (mu p) x) x := ((contDiff_mu p).differentiable one_ne_zero x).hasFDerivAt
    have a2 : HasFDerivAt (it p) (fderiv ℂ (it p) x) x := ((contDiff_it p).differentiable one_ne_zero x).hasFDerivAt
    have a3 : HasFDerivAt (Phi p) ((fderiv ℂ (mu p) x).prod (fderiv ℂ (it p) x - ContinuousLinearMap.snd ℂ ℂ ℂ)) x := a1.prodMk (a2.sub hasFDerivAt_snd)
    rw [a3.fderiv]; rfl
  rw [hd, Prod.mk_eq_zero, fderiv_mu (fun j _ => by rw [it_cycle]; exact h0 _), mu_cycle, mul_eq_zero] at h
  obtain ⟨h3, h4⟩ := h
  have h3 := h3.resolve_left hm0
  -- the derivatives along the cycle
  let β : ℕ → ℂ := fun j => fderiv ℂ (it j) x v
  have hβ0 : β 0 = v.2 := fderiv_it_zero x v
  have hβ : ∀ j, β (j + 1) = 2 * B.b j * β j + v.1 := fun j => by show fderiv ℂ (it (j + 1)) x v = _; rw [fderiv_it_succ, it_cycle]
  have hβp : β p = β 0 := by rw [hβ0]; exact sub_eq_zero.1 h4
  obtain ⟨β', hβ'0, hβ'⟩ := exists_cyclic (fun k x => 2 * B.b k * x + v.1) (β 0) (by
    have : ∀ n : ℕ, (Nat.rec (β 0) (fun n x => 2 * B.b (n : ZMod p) * x + v.1) n : ℂ) = β n := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [hβ, ← ih]
    rw [this, hβp])
  have hββ : ∀ n : ℕ, β n = β' (n : ZMod p) := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero, hβ'0]
    | succ n ih => rw [Nat.cast_succ, hβ', hβ, ih]
  obtain ⟨r, hr⟩ := exists_r B h2 h0
  have hsum : ∑ k, β' k / B.b k = 0 := by
    rw [← sum_range_eq fun k => β' k / B.b k, ← h3]
    exact Finset.sum_congr rfl fun j _ => by rw [← hββ, it_cycle]
  -- the pairing of the two recurrences
  have hpair : v.1 * ∑ k, r k = ∑ k, β' k / B.b k := by
    have e1 : ∑ k, r (k + 1) * β' (k + 1) = ∑ k, r k * β' k := Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) fun k => r k * β' k
    have e2 : ∑ k, r (k + 1) = ∑ k, r k := Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) r
    have e3 : ∀ k, r (k + 1) * β' (k + 1) = r k * β' k - β' k / B.b k + v.1 * r (k + 1) := fun k => by
      rw [hβ']; have := h0 k
      have e4 : r (k + 1) * (2 * B.b k) = r k - 1 / B.b k := by rw [hr]; field_simp
      linear_combination β' k * e4
    rw [Finset.sum_congr rfl fun k _ => e3 k, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, e2] at e1
    linear_combination e1
  have hne := sum_ne_zero (r := r) B.inj (fun k => B.step k) h1 hr
  rw [hsum, mul_eq_zero] at hpair
  have hv1 : v.1 = 0 := hpair.resolve_right hne
  -- so the parameter does not move, and the point does not move either
  have hv2 : v.2 = 0 := by
    have e1 : ∀ n : ℕ, β n = (∏ j ∈ Finset.range n, 2 * B.b (j : ZMod p)) * β 0 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [hβ, hv1, ih, Finset.prod_range_succ]; ring
    have e2 := e1 p
    rw [hβp, show ∏ j ∈ Finset.range p, 2 * B.b (j : ZMod p) = B.mult by rw [← mu_cycle B]; exact Finset.prod_congr rfl fun j _ => by rw [it_cycle]] at e2
    have e3 : (B.mult - 1) * β 0 = 0 := by linear_combination -e2
    rw [← hβ0]; exact (mul_eq_zero.1 e3).resolve_left (sub_ne_zero.2 h2)
  exact Prod.ext hv1 hv2

/-- If the parameter does not move, the return moves by the multiplier. -/
lemma fderiv_it_of_fst {x v : ℂ × ℂ} (hv : v.1 = 0) (n : ℕ) : fderiv ℂ (it n) x v = mu n x * v.2 := by
  induction n with
  | zero => rw [fderiv_it_zero]; simp [mu]
  | succ n ih =>
    rw [fderiv_it_succ, hv, ih, mu, mu, Finset.prod_range_succ]; ring

/-- **The parameter as a function of the multiplier.** -/
theorem exists_chart (B : Cycle c p) (h1 : ‖B.mult‖ = 1) (h2 : B.mult ≠ 1) :
    ∃ ρ > 0, ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (ball B.mult ρ) ∧ InjOn Ψ (ball B.mult ρ) ∧ Ψ B.mult = c ∧ ∀ y ∈ ball B.mult ρ, ∃ W : Cycle (Ψ y) p, W.mult = y := by
  set x : ℂ × ℂ := (c, B.b 0) with hx
  set l := B.mult with hl
  have hPx : Phi p x = (l, 0) := by
    show (mu p x, it p x - x.2) = _
    rw [mu_cycle, it_cycle, ZMod.natCast_self, sub_self]
  -- the derivative is invertible
  let D : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) := (fderiv ℂ (Phi p) x : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
  have hD : Injective D := (injective_iff_map_eq_zero D).2 fun v hv => fderiv_Phi_injective B h1 h2 hv
  let D' : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := (LinearEquiv.ofInjectiveEndo D hD).toContinuousLinearEquiv
  have hD'v : ∀ v, D' v = fderiv ℂ (Phi p) x v := fun v => rfl
  have hf' : HasFDerivAt (Phi p) (D' : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) x := by
    have h3 := ((contDiff_Phi p).differentiable one_ne_zero x).hasFDerivAt
    exact h3.congr_fderiv (by ext v <;> rfl)
  have hcd : ContDiffAt ℂ 1 (Phi p) x := (contDiff_Phi p).contDiffAt
  have hst := hcd.hasStrictFDerivAt' hf' one_ne_zero
  let E : ℂ × ℂ → ℂ × ℂ := hst.localInverse (Phi p) D' x
  have hE0 : E (l, 0) = x := by rw [← hPx]; exact hst.localInverse_apply_image
  have hEd : HasStrictFDerivAt E (D'.symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (l, 0) := by rw [← hPx]; exact hst.to_localInverse
  have hEc : ContDiffAt ℂ 1 E (l, 0) := by rw [← hPx]; exact hcd.to_localInverse hf' one_ne_zero
  have hEr : ∀ᶠ w in 𝓝 ((l, 0) : ℂ × ℂ), Phi p (E w) = w := by rw [← hPx]; exact hst.eventually_right_inverse
  -- along the line `(y, 0)`
  have hline : Continuous fun y : ℂ => ((y, 0) : ℂ × ℂ) := by fun_prop
  have hlt : Tendsto (fun y : ℂ => ((y, 0) : ℂ × ℂ)) (𝓝 l) (𝓝 (l, 0)) := hline.tendsto l
  let Ψ : ℂ → ℂ := fun y => (E (y, 0)).1
  have hΨd : HasDerivAt Ψ (D'.symm (1, 0)).1 l := by
    have h3 : HasDerivAt (fun y : ℂ => ((y, 0) : ℂ × ℂ)) (1, 0) l := (hasDerivAt_id l).prodMk (hasDerivAt_const l 0)
    have h4 := hEd.hasFDerivAt.comp_hasDerivAt l h3
    exact (hasFDerivAt_fst (𝕜 := ℂ) (p := E (l, 0))).comp_hasDerivAt l h4
  have hne : (D'.symm (1, 0)).1 ≠ 0 := fun h3 => by
    set v := D'.symm (1, 0) with hv
    have h4 : fderiv ℂ (Phi p) x v = (1, 0) := by rw [← hD'v, hv, D'.apply_symm_apply]
    have h5 : fderiv ℂ (it p) x v - v.2 = 0 := by
      have a1 : HasFDerivAt (mu p) (fderiv ℂ (mu p) x) x := ((contDiff_mu p).differentiable one_ne_zero x).hasFDerivAt
      have a2 : HasFDerivAt (it p) (fderiv ℂ (it p) x) x := ((contDiff_it p).differentiable one_ne_zero x).hasFDerivAt
      have a3 : HasFDerivAt (Phi p) ((fderiv ℂ (mu p) x).prod (fderiv ℂ (it p) x - ContinuousLinearMap.snd ℂ ℂ ℂ)) x := a1.prodMk (a2.sub hasFDerivAt_snd)
      rw [a3.fderiv] at h4
      exact congrArg Prod.snd h4
    rw [fderiv_it_of_fst h3, mu_cycle] at h5
    have h6 : v.2 = 0 := (mul_eq_zero.1 (show (B.mult - 1) * v.2 = 0 by linear_combination h5)).resolve_left (sub_ne_zero.2 h2)
    have h7 : v = 0 := Prod.ext h3 h6
    rw [h7, map_zero] at h4
    exact zero_ne_one (congrArg Prod.fst h4)
  -- near `l`: differentiable, a right inverse, and `p` different points
  have ev1 : ∀ᶠ y in 𝓝 l, DifferentiableAt ℂ Ψ y := by
    filter_upwards [hlt.eventually (hEc.eventually (by simp))] with y hy
    have h3 : DifferentiableAt ℂ E (y, 0) := hy.differentiableAt one_ne_zero
    have h4 : DifferentiableAt ℂ (fun y : ℂ => ((y, 0) : ℂ × ℂ)) y := differentiableAt_id.prodMk (differentiableAt_const _)
    exact (h3.comp y h4).fst
  have ev2 : ∀ᶠ y in 𝓝 l, Phi p (E (y, 0)) = (y, 0) := hlt.eventually hEr
  have ev3 : ∀ᶠ y in 𝓝 l, ∀ i ∈ Finset.range p, ∀ j ∈ Finset.range p, i ≠ j → it i (E (y, 0)) ≠ it j (E (y, 0)) := by
    have hc : ∀ i, ContinuousAt (fun y : ℂ => it i (E (y, 0))) l := fun i => by
      have h3 : ContinuousAt E (l, 0) := hEc.continuousAt
      have h4 : ContinuousAt (fun y : ℂ => E (y, 0)) l := ContinuousAt.comp (f := fun y : ℂ => ((y, 0) : ℂ × ℂ)) h3 hline.continuousAt
      exact (contDiff_it i).continuous.continuousAt.comp h4
    refine (Finset.eventually_all _).2 fun i hi => (Finset.eventually_all _).2 fun j hj => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun y h => absurd hij h
    have h3 : it i (E (l, 0)) ≠ it j (E (l, 0)) := by
      rw [hE0, it_cycle, it_cycle]
      intro h
      have h4 := congrArg ZMod.val (B.inj h)
      rw [ZMod.val_cast_of_lt (Finset.mem_range.1 hi), ZMod.val_cast_of_lt (Finset.mem_range.1 hj)] at h4
      exact hij h4
    filter_upwards [((hc i).sub (hc j)).eventually_ne (sub_ne_zero.2 h3)] with y hy _ h
    exact hy (sub_eq_zero.2 h)
  obtain ⟨ρ₁, hρ₁, h3⟩ := Metric.eventually_nhds_iff_ball.1 ev1
  have hdo : DifferentiableOn ℂ Ψ (ball l ρ₁) := fun y hy => (h3 y hy).differentiableWithinAt
  have hst2 : HasStrictDerivAt Ψ (D'.symm (1, 0)).1 l := by
    have := (hdo.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hρ₁))).hasStrictDerivAt
    rwa [hΨd.deriv] at this
  have ev4 := hst2.eventually_left_inverse hne
  obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and (ev2.and (ev3.and ev4)))
  refine ⟨ρ, hρ, Ψ, fun y hy => (h4 y hy).1.differentiableWithinAt, fun y hy y' hy' h => ?_, by show (E (l, 0)).1 = c; rw [hE0], fun y hy => ?_⟩
  · rw [← (h4 y hy).2.2.2, ← (h4 y' hy').2.2.2, h]
  · obtain ⟨-, h5, h6, -⟩ := h4 y hy
    have h7 : mu p (E (y, 0)) = y := congrArg Prod.fst h5
    have h8 : it p (E (y, 0)) = (E (y, 0)).2 := sub_eq_zero.1 (congrArg Prod.snd h5)
    have hper : (f (Ψ y))^[p] (E (y, 0)).2 = (E (y, 0)).2 := by rw [it_eq] at h8; exact h8
    let W : Cycle (Ψ y) p := ⟨fun i => it i.val (E (y, 0)), fun i j hij => by
        by_contra hne
        exact h6 _ (Finset.mem_range.2 (ZMod.val_lt i)) _ (Finset.mem_range.2 (ZMod.val_lt j)) (fun h => hne (ZMod.val_injective p h)) hij,
      fun i => by
        show it (i + 1).val (E (y, 0)) = f (Ψ y) (it i.val (E (y, 0)))
        rw [it_eq, it_eq, ← iterate_succ_apply' (f _), ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
        exact iter_mod hper _⟩
    refine ⟨W, Eq.trans ?_ h7⟩
    have h9 : ∀ j ∈ Finset.range p, it j (E (y, 0)) = W.b j := fun j hj => by
      show _ = it (j : ZMod p).val _
      rw [ZMod.val_cast_of_lt (Finset.mem_range.1 hj)]
    rw [mu, Finset.prod_congr rfl fun j hj => by rw [h9 j hj], Cycle.mult]
    refine (Finset.prod_bij (s := Finset.range p) (t := Finset.univ) (g := fun k => 2 * W.b k) (fun i _ => (i : ZMod p)) (fun _ _ => Finset.mem_univ _) (fun i hi j hj h => ?_) (fun k _ => ⟨k.val, Finset.mem_range.2 (ZMod.val_lt k), ZMod.natCast_zmod_val k⟩) fun j _ => rfl).symm
    have h2 := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (Finset.mem_range.1 hi), ZMod.val_cast_of_lt (Finset.mem_range.1 hj)] at h2

end MLC.Neutral
