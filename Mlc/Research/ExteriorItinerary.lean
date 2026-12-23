import Mlc.Research.HalfLimb
import Mlc.Foundations.FDynExteriorLimit
import Mlc.Foundations.FDynPointSide

/-!
# Outside `M`: rays with one itinerary land together

Let `c = R_ξ(r) ∉ M`. The dynamical rays `ξ/2`, `ξ/2 + 1/2` meet at the critical point, and the continued rays off them have a side. On the
domain `{G < G(c)}` the two branches `±Q` of the inverse of `f_c` belong to the two sides (`exists_branch_of_exterior`).

* `exists_signed_branch`: for continued rays of angles `ϑ_i`, `ϑ_i + κ_i ∈ (ξ/2, ξ/2 + 1/2)` with `κ_i ∈ {0, 1/2, -1/2}`, the branch of the
  side of `ϑ_i` maps `f(z_i)` to the landing point `z_i`.
* **`landing_eq_of_itineraries`**: two periodic rays with the same sides for all their images land at one point. This generalizes
  `fc_eq_self_of_exterior`, where all the sides are the same. `landing_eq_of_itinerary` is the case of two rays of one cycle.
* `landing_ne_of_sides`: two continued rays on different sides do not land together.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-- Above the critical level the ray `θ + 1/2` is the image of the ray `θ` under `z ↦ -z`, inside `M` or not. -/
lemma dynRay_add_half {θ s : ℝ} (hs : eG c < s) : dynRay c (θ + 1 / 2) s = -dynRay c θ s := by
  have hs1 : 1 ≤ eG c := Real.one_le_exp (green_function_nonneg c 0)
  have h : fc c (dynRay c (θ + 1 / 2) s) = fc c (dynRay c θ s) := by
    rw [fc_dynRay hs, fc_dynRay hs, show 2 * (θ + 1 / 2) = 2 * θ + ((1 : ℤ) : ℝ) by push_cast; ring]
    exact dynRay_add_int c _ _ (by nlinarith)
  refine (fc_eq_fc_iff.1 h).resolve_left fun e => ?_
  obtain ⟨-, k, hk⟩ := dynRay_eq hs hs e
  have h1 : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  have : 2 * k = 1 := by exact_mod_cast h1
  omega

/-- A continued ray of `f_c` of angle `θ`, with the landing point `z`. -/
structure ContRay (c : ℂ) (θ : ℝ) (E : ℝ → ℂ) (z : ℂ) : Prop where
  cont : ContinuousOn E (Ioi 1)
  lands : Tendsto E (𝓝[>] 1) (𝓝 z)
  eq : ∀ s : ℝ, Real.exp (green_function c 0) < s → E s = dynRay c θ s
  green : ∀ s : ℝ, 1 < s → green_function c (E s) = Real.log s

lemma ContRay.neg {θ : ℝ} {E : ℝ → ℂ} {z : ℂ} (h : ContRay c θ E z) {κ : ℝ} (hκ : κ = 1 / 2 ∨ κ = -(1 / 2)) :
    ContRay c (θ + κ) (fun s => -E s) (-z) := by
  refine ⟨h.cont.neg, h.lands.neg, fun s hs => ?_, fun s hs => ?_⟩
  · have hs0 : 0 < s := (Real.exp_pos _).trans hs
    rw [h.eq s hs, ← dynRay_add_half hs]
    rcases hκ with rfl | rfl
    · rfl
    · rw [show θ + 1 / 2 = θ + -(1 / 2) + ((1 : ℤ) : ℝ) by push_cast; ring]
      exact dynRay_add_int c _ _ hs0
  · have h1 := PuzzleBase.green_fc (c := c) (-E s)
    rw [fc_neg, PuzzleBase.green_fc, h.green s hs] at h1
    linarith

/-- The sign of a side. -/
def sideSign (κ : ℝ) : ℂ := open scoped Classical in if κ = 0 then 1 else -1

lemma sideSign_cases (κ : ℝ) : sideSign κ = 1 ∨ sideSign κ = -1 := by
  unfold sideSign; split_ifs <;> simp

/-- **The branches of the two sides.** -/
theorem exists_signed_branch {ξ r : ℝ} (hr : 1 < r) (hcξ : paraRay ξ r = c) {ϑ κ : ℕ → ℝ} {E : ℕ → ℝ → ℂ} {z : ℕ → ℂ}
    (hE : ∀ j, ContRay c (ϑ j) (E j) (z j)) (hκ : ∀ j, κ j = 0 ∨ κ j = 1 / 2 ∨ κ j = -(1 / 2))
    (hside : ∀ j, ξ / 2 < ϑ j + κ j ∧ ϑ j + κ j < ξ / 2 + 1 / 2) :
    0 < green_function c 0 ∧ ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q {x | green_function c x < 2 * green_function c 0} ∧
      MapsTo Q {x | green_function c x < 2 * green_function c 0} {x | green_function c x < 2 * green_function c 0} ∧
      (∀ x, green_function c x < 2 * green_function c 0 → fc c (Q x) = x) ∧ ∀ j, sideSign (κ j) * Q (fc c (z j)) = z j := by
  classical
  have hE' : ∀ j, ContRay c (ϑ j + κ j) (fun s => sideSign (κ j) * E j s) (sideSign (κ j) * z j) := by
    intro j
    by_cases h : κ j = 0
    · simpa [sideSign, h] using hE j
    · simpa [sideSign, h] using (hE j).neg ((hκ j).resolve_left h)
  obtain ⟨h0, Q, h1, h2, h3, h4⟩ := exists_branch_of_exterior hr hcξ hside (fun j => (hE' j).cont) (fun j => (hE' j).lands)
    (fun j => (hE' j).eq) (fun j => (hE' j).green)
  refine ⟨h0, Q, h1, h2, h3, fun j => ?_⟩
  have h := h4 j
  rcases sideSign_cases (κ j) with e | e <;> rw [e] at h ⊢
  · rw [one_mul] at h ⊢; exact h
  · rw [neg_one_mul, fc_neg] at h
    rw [h]; ring

/-- **Different sides, different landing points.** -/
theorem landing_ne_of_sides {ξ r : ℝ} (hr : 1 < r) (hcξ : paraRay ξ r = c) {θ θ' : ℝ} {E E' : ℝ → ℂ} {z z' : ℂ}
    (hE : ContRay c θ E z) (hE' : ContRay c θ' E' z') {κ : ℝ} (hκ : κ = 1 / 2 ∨ κ = -(1 / 2))
    (h1 : ξ / 2 < θ ∧ θ < ξ / 2 + 1 / 2) (h2 : ξ / 2 < θ' + κ ∧ θ' + κ < ξ / 2 + 1 / 2) : z ≠ z' := by
  rintro rfl
  have hκ0 : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
  obtain ⟨h0, Q, -, -, -, hQ⟩ := exists_signed_branch hr hcξ (ϑ := fun j => if j = 0 then θ else θ') (κ := fun j => if j = 0 then 0 else κ)
    (E := fun j => if j = 0 then E else E') (z := fun _ => z)
    (fun j => by by_cases h : j = 0 <;> simp only [h, ite_true, ite_false]; exacts [hE, hE'])
    (fun j => by by_cases h : j = 0 <;> simp only [h, ite_true, ite_false]; exacts [Or.inl trivial, Or.inr hκ])
    (fun j => by by_cases h : j = 0 <;> simp only [h, ite_true, ite_false]; exacts [by simpa using h1, h2])
  have q0 := hQ 0
  have q1 := hQ 1
  simp only [ite_true, one_ne_zero, ite_false, sideSign, hκ0] at q0 q1
  have hz : z = 0 := by
    have : z = -z := by linear_combination -q0 - q1
    exact self_eq_neg.1 this
  have hg := green_landing_zero hE.lands hE.green
  rw [hz] at hg
  linarith

/-- **One itinerary, one landing point.** Let the continued rays `ϑ_j`, `ϑ'_j` of `f_c`, `c = R_ξ(r)`, land at the points `z_j`, `z'_j` of two
cycles, `f(z_j) = z_{j+1}`, `z_N = z_0`, the first one repelling. If the rays `ϑ_j`, `ϑ'_j` are on one side of the critical rays for every `j`,
then `z'_0 = z_0`. -/
theorem landing_eq_of_itineraries {ξ r : ℝ} (hr : 1 < r) (hcξ : paraRay ξ r = c) {ϑ κ ϑ' κ' : ℕ → ℝ} {E E' : ℕ → ℝ → ℂ} {z z' : ℕ → ℂ}
    (hE : ∀ j, ContRay c (ϑ j) (E j) (z j)) (hE' : ∀ j, ContRay c (ϑ' j) (E' j) (z' j))
    (hκ : ∀ j, κ j = 0 ∨ κ j = 1 / 2 ∨ κ j = -(1 / 2)) (hκ' : ∀ j, κ' j = 0 ∨ κ' j = 1 / 2 ∨ κ' j = -(1 / 2))
    (hside : ∀ j, ξ / 2 < ϑ j + κ j ∧ ϑ j + κ j < ξ / 2 + 1 / 2) (hside' : ∀ j, ξ / 2 < ϑ' j + κ' j ∧ ϑ' j + κ' j < ξ / 2 + 1 / 2)
    (hz : ∀ j, fc c (z j) = z (j + 1)) (hz' : ∀ j, fc c (z' j) = z' (j + 1)) {N : ℕ} (hper : z N = z 0) (hper' : z' N = z' 0)
    (hsign : ∀ j, sideSign (κ' j) = sideSign (κ j)) (hrep : 1 < ‖deriv ((fc c)^[N]) (z 0)‖) : z' 0 = z 0 := by
  obtain ⟨hG0, Q, hQd, hQD, hfQ, hQQ⟩ := exists_signed_branch hr hcξ (ϑ := fun j => if j % 2 = 0 then ϑ (j / 2) else ϑ' (j / 2))
    (κ := fun j => if j % 2 = 0 then κ (j / 2) else κ' (j / 2)) (E := fun j => if j % 2 = 0 then E (j / 2) else E' (j / 2))
    (z := fun j => if j % 2 = 0 then z (j / 2) else z' (j / 2))
    (fun j => by by_cases h : j % 2 = 0 <;> simp only [h, ite_true, ite_false]; exacts [hE _, hE' _])
    (fun j => by by_cases h : j % 2 = 0 <;> simp only [h, ite_true, ite_false]; exacts [hκ _, hκ' _])
    (fun j => by by_cases h : j % 2 = 0 <;> simp only [h, ite_true, ite_false]; exacts [hside _, hside' _])
  have hQ : ∀ j, sideSign (κ j) * Q (fc c (z j)) = z j := fun j => by
    have := hQQ (2 * j)
    simpa using this
  have hQ' : ∀ j, sideSign (κ j) * Q (fc c (z' j)) = z' j := fun j => by
    have := hQQ (2 * j + 1)
    have e1 : (2 * j + 1) % 2 = 1 := by omega
    have e2 : (2 * j + 1) / 2 = j := by omega
    simp only [e1, e2, one_ne_zero, ite_false] at this
    rw [← hsign]; exact this
  set D : Set ℂ := {x | green_function c x < 2 * green_function c 0} with hD
  have hDc : IsPreconnected D := isPreconnected_sublevel_green (by linarith)
  have hDo : IsOpen D := isOpen_lt (continuous_green_function c) continuous_const
  have hzD : ∀ j, z j ∈ D := fun j => by
    show green_function c (z j) < 2 * green_function c 0
    rw [green_landing_zero (hE j).lands (hE j).green]; linarith
  have hzD' : ∀ j, z' j ∈ D := fun j => by
    show green_function c (z' j) < 2 * green_function c 0
    rw [green_landing_zero (hE' j).lands (hE' j).green]; linarith
  -- the branches `±Q`
  have hsD : ∀ κ : ℝ, MapsTo (fun x => sideSign κ * Q x) D D := by
    intro κ x hx
    rcases sideSign_cases κ with e | e <;> simp only [e]
    · rw [one_mul]; exact hQD hx
    · rw [neg_one_mul]
      have h1 := PuzzleBase.green_fc (c := c) (-Q x)
      rw [fc_neg, PuzzleBase.green_fc] at h1
      have h2 : green_function c (Q x) < 2 * green_function c 0 := hQD hx
      show green_function c (-Q x) < 2 * green_function c 0
      linarith
  have hsf : ∀ κ : ℝ, ∀ x ∈ D, fc c (sideSign κ * Q x) = x := by
    intro κ x hx
    rcases sideSign_cases κ with e | e <;> simp only [e]
    · rw [one_mul]; exact hfQ x hx
    · rw [neg_one_mul, fc_neg]; exact hfQ x hx
  -- the composition of the branches of the sides of `ϑ_0, …, ϑ_{k-1}`
  let B : ℕ → ℂ → ℂ := fun k => k.rec id fun k F x => F (sideSign (κ k) * Q x)
  have hB : ∀ k, DifferentiableOn ℂ (B k) D ∧ MapsTo (B k) D D ∧ (∀ x ∈ D, (fc c)^[k] (B k x) = x) ∧ B k (z k) = z 0 ∧
      B k (z' k) = z' 0 := by
    intro k
    induction k with
    | zero => exact ⟨differentiableOn_id, fun x hx => hx, fun x _ => rfl, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih
      refine ⟨i1.comp (hQd.const_mul _) (hsD _), fun x hx => i2 (hsD _ hx), fun x hx => ?_, ?_, ?_⟩
      · show (fc c)^[k + 1] (B k (sideSign (κ k) * Q x)) = x
        rw [Function.iterate_succ_apply', i3 _ (hsD _ hx), hsf _ x hx]
      · show B k (sideSign (κ k) * Q (z (k + 1))) = z 0
        rw [← hz, hQ k, i4]
      · show B k (sideSign (κ k) * Q (z' (k + 1))) = z' 0
        rw [← hz', hQ' k, i5]
  -- `B_N` fixes both points, and attracts at `z_0`
  obtain ⟨hPd, hPD, hfP, p0, pq⟩ := hB N
  rw [hper] at p0
  rw [hper'] at pq
  set P : ℂ → ℂ := B N with hP
  have hd : HasDerivAt P (deriv P (z 0)) (z 0) := (hPd.differentiableAt (hDo.mem_nhds (hzD 0))).hasDerivAt
  have hfd : HasDerivAt ((fc c)^[N]) (deriv ((fc c)^[N]) (z 0)) (P (z 0)) := by
    rw [p0]
    have hf : Differentiable ℂ (fc c) := by unfold fc; fun_prop
    exact (hf.iterate N (z 0)).hasDerivAt
  have hmul : deriv ((fc c)^[N]) (z 0) * deriv P (z 0) = 1 := by
    refine (hfd.comp (z 0) hd).unique ((hasDerivAt_id (z 0)).congr_of_eventuallyEq ?_)
    filter_upwards [hDo.mem_nhds (hzD 0)] with x hx using hfP x hx
  have hlt : ‖deriv P (z 0)‖ < 1 := by
    have := congrArg norm hmul
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (deriv P (z 0))]
  have hbas := tendsto_iterate_of_attracting hDo hDc hPd hPD (fun w hw => by
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hDo w hw
    exact ⟨ρ, hρ, _, hsub, fun k v hv => norm_le_of_green_le c ((hPD.iterate k (hsub hv)).le)⟩)
    (hzD 0) p0 hd hlt (z' 0) (hzD' 0)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun k => (Function.iterate_fixed pq k).symm) hbas

/-- **Two rays of one cycle** of `2q` rays, `q` steps apart: if the rays `ϑ_j`, `ϑ_{j+q}` are on one side of the critical rays for every `j`, then
`z_q = z_0`. -/
theorem landing_eq_of_itinerary {ξ r : ℝ} (hr : 1 < r) (hcξ : paraRay ξ r = c) {ϑ κ : ℕ → ℝ} {E : ℕ → ℝ → ℂ} {z : ℕ → ℂ}
    (hE : ∀ j, ContRay c (ϑ j) (E j) (z j)) (hκ : ∀ j, κ j = 0 ∨ κ j = 1 / 2 ∨ κ j = -(1 / 2))
    (hside : ∀ j, ξ / 2 < ϑ j + κ j ∧ ϑ j + κ j < ξ / 2 + 1 / 2) (hz : ∀ j, fc c (z j) = z (j + 1)) {q : ℕ}
    (hper : z (q + q) = z 0) (hsign : ∀ j, sideSign (κ (j + q)) = sideSign (κ j))
    (hrep : 1 < ‖deriv ((fc c)^[q + q]) (z 0)‖) : z q = z 0 := by
  have hit : ∀ n j, (fc c)^[n] (z j) = z (j + n) := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih => intro j; rw [Function.iterate_succ_apply, hz, ih]; congr 1; ring
  have h := landing_eq_of_itineraries hr hcξ (ϑ' := fun j => ϑ (j + q)) (κ' := fun j => κ (j + q)) (E' := fun j => E (j + q))
    (z' := fun j => z (j + q)) hE (fun j => hE _) hκ (fun j => hκ _) hside (fun j => hside _) hz
    (fun j => by rw [hz]; congr 1; ring) hper (by rw [← hit q (q + q), hper, hit]) hsign hrep
  simpa using h

end

end MLC.Quadratic
