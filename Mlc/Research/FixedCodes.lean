import Mlc.Research.ParabolicNear
import Mlc.Research.SeparatedCycle

/-!
# The fixed points of `f_c^d` and their codes

Let `c₀ ∈ M` be a limit of parameters off `M`, and let all fixed points of `f_{c₀}^d` be repelling. The two halves of the circle cut by `φ/2`, `φ/2 + 1/2`
give a code to an angle. **For parameters `R_φ(r) ∉ M` near `c₀`, `φ` irrational, each word of the length `d` is the code of the rays at a fixed point of
`f_{c₀}^d`** (`exists_fixed_of_code`).

Proof. A periodic ray lands at each of the `2^d` fixed points. For `c = R_φ(r)` near `c₀` these rays continue with their landing points. Rays that land together
have one code, as rays in different halves do not land together; rays with one code land together (`landing_eq_of_itineraries`). So the codes of the `2^d`
points are different, and there are `2^d` words.

By hand: the count is standard for `c ∉ M`; no source was used. No improvement on the literature.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c c₀ z p : ℂ} {φ x y t t' : ℝ} {d Q : ℕ}

/-- The angle `x` is in the first half `(φ/2, φ/2 + 1/2)`. -/
def Bit (φ x : ℝ) : Prop := ∃ k : ℤ, φ / 2 < x + k ∧ x + k < φ / 2 + 1 / 2

/-- The angle `x` is not at the ends of the halves. -/
def Gen (φ x : ℝ) : Prop := ∀ l : ℤ, 2 * x + l ≠ φ

lemma Gen.cases (h : Gen φ x) : Bit φ x ∨ ∃ k : ℤ, φ / 2 < x + k - 1 / 2 ∧ x + k - 1 / 2 < φ / 2 + 1 / 2 := by
  obtain ⟨k, k1, k2⟩ : ∃ k : ℤ, φ / 2 < x + k ∧ x + k ≤ φ / 2 + 1 := by
    refine ⟨⌊φ / 2 - x⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (φ / 2 - x), Int.floor_le (φ / 2 - x)]
  rcases lt_trichotomy (x + k) (φ / 2 + 1 / 2) with h1 | h1 | h1
  · exact Or.inl ⟨k, k1, h1⟩
  · exact (h (2 * k - 1) (by push_cast; linarith)).elim
  · refine Or.inr ⟨k, by linarith, lt_of_le_of_ne (by linarith) fun e => h (2 * k - 2) (by push_cast; linarith)⟩

lemma Bit.not_half (h : Bit φ x) : ¬ ∃ k : ℤ, φ / 2 < x + k - 1 / 2 ∧ x + k - 1 / 2 < φ / 2 + 1 / 2 := by
  obtain ⟨k, k1, k2⟩ := h
  rintro ⟨l, l1, l2⟩
  have e1 : (0 : ℝ) < (l - k : ℤ) := by push_cast; linarith
  have e2 : ((l - k : ℤ) : ℝ) < 1 := by push_cast; linarith
  have e1 : 0 < l - k := by exact_mod_cast e1
  have e2 : l - k < 1 := by exact_mod_cast e2
  omega

lemma sameHalf_iff (hx : Gen φ x) (hy : Gen φ y) : SameHalf φ x y ↔ (Bit φ x ↔ Bit φ y) := by
  constructor
  · rintro ⟨k, l, κ, rfl | rfl, h1, h2⟩
    · simp only [sub_zero] at h1 h2
      exact ⟨fun _ => ⟨l, h2⟩, fun _ => ⟨k, h1⟩⟩
    · exact ⟨fun h => (h.not_half ⟨k, h1⟩).elim, fun h => (h.not_half ⟨l, h2⟩).elim⟩
  · intro h
    rcases hx.cases with h1 | ⟨k, h1⟩
    · obtain ⟨k, h1'⟩ := id h1
      obtain ⟨l, h2⟩ := h.1 h1
      exact ⟨k, l, 0, Or.inl rfl, by simpa using h1', by simpa using h2⟩
    · rcases hy.cases with h2 | ⟨l, h2⟩
      · exact ((h.2 h2).not_half ⟨k, h1⟩).elim
      · exact ⟨k, l, 1 / 2, Or.inr rfl, h1, h2⟩

lemma Gen.of_irrational (hφ : Irrational φ) (hQ : 1 ≤ Q) (ht : ∃ j : ℤ, (2 : ℝ) ^ Q * t = t + j) (i : ℕ) : Gen φ (2 ^ i * t) := by
  intro l h
  obtain ⟨j, hj⟩ := ht
  have h1 : (1 : ℝ) < 2 ^ Q := one_lt_pow₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ Q - 1 ≠ 0 := by linarith
  refine hφ ⟨2 * (2 ^ i * (j / (2 ^ Q - 1))) + l, ?_⟩
  push_cast
  rw [← h]
  have : t = j / (2 ^ Q - 1) := by rw [eq_div_iff h2]; linear_combination hj
  rw [← this]

/-- Two orbits of periodic rays at repelling points, continued to all `c` near `c₀`. -/
lemma eventually_continued_pair (hd : c₀ ∈ MandelbrotSet) (hp : 1 ≤ Q) (ht : ∃ j : ℤ, (2 : ℝ) ^ Q * t = t + j) (ht' : ∃ j : ℤ, (2 : ℝ) ^ Q * t' = t' + j)
    (hz : Lands c₀ t z) (hz' : Lands c₀ t' z) (hr : 1 < ‖deriv ((fc c₀)^[Q]) z‖) :
    ∀ᶠ c in 𝓝 c₀, ∀ i, ∃ (E E' : ℝ → ℂ) (w : ℂ), ContRay c (2 ^ i * t) E w ∧ ContRay c (2 ^ i * t') E' w := by
  obtain ⟨m, hm⟩ := id ht
  obtain ⟨m', hm'⟩ := id ht'
  have hper : ∀ {x : ℝ} {n : ℤ}, (2 : ℝ) ^ Q * x = x + n → ∀ i : ℕ, (2 : ℝ) ^ Q * (2 ^ i * x) = 2 ^ i * x + ((2 ^ i * n : ℤ) : ℝ) := fun h i => by
    push_cast; linear_combination (2 : ℝ) ^ i * h
  have hfz := iterate_fixed_of_landing hd hm hz
  have hrep : ∀ i : ℕ, 1 < ‖deriv ((fc c₀)^[Q]) ((fc c₀)^[i] z)‖ := fun i => by
    rwa [deriv_iterate_cycle hp hfz (fun h0 => by rw [h0, norm_zero] at hr; linarith) i]
  have hmod : ∀ j, j % Q < Q := fun j => Nat.mod_lt _ hp
  let ϑ : ℕ → ℝ := fun i => if i < Q then 2 ^ i * t else 2 ^ (i - Q) * t'
  let Z : ℕ → ℂ := fun i => if i < Q then (fc c₀)^[i] z else (fc c₀)^[i - Q] z
  let σ : ℕ → ℕ := fun i => if i < Q then (i + 1) % Q else Q + (i - Q + 1) % Q
  have hstep : ∀ i < Q, fc c₀ ((fc c₀)^[i] z) = (fc c₀)^[(i + 1) % Q] z := fun i hi => by
    rw [← Function.iterate_succ_apply' (fc c₀)]
    rcases (show i + 1 ≤ Q by omega).lt_or_eq with h | h
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.succ_eq_add_one, h, Nat.mod_self, hfz]; rfl
  have hev := eventually_continued_points hd hp (n := Q + Q) (σ := σ) (ϑ := ϑ) (Z := Z)
    (fun i _ => by
      simp only [σ]; split_ifs
      · linarith [hmod (i + 1)]
      · linarith [hmod (i - Q + 1)])
    (fun i _ => by simp only [ϑ]; split_ifs; exacts [⟨_, hper hm i⟩, ⟨_, hper hm' _⟩])
    (fun i _ => by simp only [ϑ, Z]; split_ifs; exacts [Lands.iterate hd hz i, Lands.iterate hd hz' _])
    (fun i _ => by simp only [Z]; split_ifs; exacts [hrep i, hrep _])
    (fun i hi => by
      simp only [Z, σ]
      by_cases h : i < Q
      · simp only [h, hmod, ite_true]; exact hstep i h
      · have h1 : ¬ Q + (i - Q + 1) % Q < Q := by omega
        simp only [h, h1, ite_false, Nat.add_sub_cancel_left]; exact hstep _ (by omega))
  filter_upwards [hev] with c ⟨E, w, hE, hiff⟩ i
  have hi := hmod i
  have hC : ∀ i < Q + Q, ContRay c (ϑ i) (E i) (w i) := fun i hi => by
    obtain ⟨h1, h2, h3, h4, -⟩ := hE i hi; exact ⟨h1, h2, h3, h4⟩
  have e1 : ϑ (i % Q) = 2 ^ (i % Q) * t := by simp only [ϑ, hmod, ite_true]
  have e2 : ϑ (Q + i % Q) = 2 ^ (i % Q) * t' := by simp only [ϑ, show ¬ Q + i % Q < Q by omega, ite_false, Nat.add_sub_cancel_left]
  have e3 : w (Q + i % Q) = w (i % Q) := (hiff _ (by omega) _ (by omega)).2 (by
    simp only [Z, hmod, show ¬ Q + i % Q < Q by omega, ite_true, ite_false, Nat.add_sub_cancel_left])
  obtain ⟨l, hl⟩ := exists_pow_mod hm i
  obtain ⟨l', hl'⟩ := exists_pow_mod hm' i
  have r1 := (hC (i % Q) (by omega)).add_int l
  have r2 := (hC (Q + i % Q) (by omega)).add_int l'
  rw [e1, ← hl] at r1
  rw [e2, ← hl', e3] at r2
  exact ⟨_, _, _, r1, r2⟩

/-- **Rays that land together have one code** for the parameters off `M` near `c₀`. -/
lemma eventually_bit_iff (hd : c₀ ∈ MandelbrotSet) (hp : 1 ≤ Q) (ht : ∃ j : ℤ, (2 : ℝ) ^ Q * t = t + j) (ht' : ∃ j : ℤ, (2 : ℝ) ^ Q * t' = t' + j)
    (hz : Lands c₀ t z) (hz' : Lands c₀ t' z) (hr : 1 < ‖deriv ((fc c₀)^[Q]) z‖) :
    ∀ᶠ c in 𝓝 c₀, ∀ φ r : ℝ, 1 < r → Irrational φ → paraRay φ r = c → ∀ i, (Bit φ (2 ^ i * t) ↔ Bit φ (2 ^ i * t')) := by
  filter_upwards [eventually_continued_pair hd hp ht ht' hz hz' hr] with c h φ r hr1 hφ hcφ i
  obtain ⟨E, E', w, h1, h2⟩ := h i
  have g1 := Gen.of_irrational hφ hp ht i
  have g2 := Gen.of_irrational hφ hp ht' i
  have h3 : ¬ SameHalf φ (2 ^ i * t) (2 ^ i * t' - 1 / 2) := not_sameHalf_of_opposite hr1 hcφ h1 (by rwa [sub_add_cancel])
  rcases g1.cases with b1 | ⟨k, k1⟩ <;> rcases g2.cases with b2 | ⟨l, l1⟩
  · exact ⟨fun _ => b2, fun _ => b1⟩
  · obtain ⟨k, k1⟩ := b1
    exact (h3 ⟨k, l, 0, Or.inl rfl, by simpa using k1, by constructor <;> linarith [l1.1, l1.2]⟩).elim
  · obtain ⟨l, l1⟩ := b2
    exact (h3 ⟨k, l + 1, 1 / 2, Or.inr rfl, k1, by push_cast; constructor <;> linarith [l1.1, l1.2]⟩).elim
  · exact ⟨fun h => (h.not_half ⟨k, k1⟩).elim, fun h => (h.not_half ⟨l, l1⟩).elim⟩

/-- `f_c^d` has `2^d` fixed points, if none has the multiplier `1`. -/
lemma card_fixed (hd : 1 ≤ d) (h : ∀ p, (fc c)^[d] p = p → deriv ((fc c)^[d]) p ≠ 1) :
    ∃ S : Finset ℂ, S.card = 2 ^ d ∧ ∀ p, p ∈ S ↔ (fc c)^[d] p = p := by
  classical
  obtain ⟨hm, hdeg⟩ := parGc_monic hd c
  have hmem : ∀ p, p ∈ (parGc d c).roots ↔ (fc c)^[d] p = p := fun p => by
    rw [Polynomial.mem_roots hm.ne_zero, Polynomial.IsRoot.def, eval_parGc, sub_eq_zero]
  refine ⟨(parGc d c).roots.toFinset, ?_, fun p => by rw [Multiset.mem_toFinset, hmem]⟩
  have hnd : (parGc d c).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro p
    rw [Polynomial.count_roots]
    by_contra hlt
    have h1 := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hm.ne_zero).1 (not_le.1 hlt)
    have h2 := h1.1
    rw [Polynomial.IsRoot.def, eval_parGc, sub_eq_zero] at h2
    have h3 := h1.2
    rw [Polynomial.IsRoot.def, eval_derivative_parGc, sub_eq_zero] at h3
    exact h p h2 h3
  rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hdeg]

/-- Near a limit of parameters off `M` there are points of parameter rays with irrational angles. -/
lemma exists_irrational_ray (hcl : c₀ ∈ closure (MandelbrotSet : Set ℂ)ᶜ) {U : ℂ → Prop} (hU : ∀ᶠ c in 𝓝 c₀, U c) :
    ∃ φ r : ℝ, 1 < r ∧ Irrational φ ∧ U (paraRay φ r) := by
  obtain ⟨O, hO, hOo, hO₀⟩ := _root_.eventually_nhds_iff.1 hU
  obtain ⟨c, hcO, hcM⟩ := mem_closure_iff.1 hcl O hOo hO₀
  obtain ⟨φ₀, r, hr, rfl⟩ := exists_paraRay_of_not_mem hcM
  have hcont : ContinuousAt (fun φ => paraRay φ r) φ₀ := by
    have h1 : ContinuousAt psiM (paraRayPt φ₀ r) := continuousOn_psiM.continuousAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds (one_lt_norm_paraRayPt hr))
    exact ContinuousAt.comp (g := psiM) (f := fun φ => paraRayPt φ r) h1 (by unfold paraRayPt; fun_prop)
  have hne : {φ | paraRay φ r ∈ O} ∈ 𝓝 φ₀ := hcont (hOo.mem_nhds hcO)
  obtain ⟨φ, hφ2, hφ1⟩ := (dense_irrational.inter_nhds_nonempty hne)
  exact ⟨φ, r, hr, hφ2, hO _ hφ1⟩

/-- **Each word is the code of a fixed point.** -/
theorem exists_fixed_of_code (hc : c₀ ∈ MandelbrotSet) (hcl : c₀ ∈ closure (MandelbrotSet : Set ℂ)ᶜ) (hd : 1 ≤ d)
    (hrep : ∀ p, (fc c₀)^[d] p = p → 1 < ‖deriv ((fc c₀)^[d]) p‖) {U : ℂ → Prop} (hU : ∀ᶠ c in 𝓝 c₀, U c) :
    ∃ φ r : ℝ, 1 < r ∧ Irrational φ ∧ U (paraRay φ r) ∧ ∀ (l : ℤ) (code : ℕ → Prop), ∃ (p : ℂ) (t : ℝ) (Q : ℕ), (fc c₀)^[d] p = p ∧ Lands c₀ t p ∧ 1 ≤ Q ∧
      (∃ j : ℤ, (2 : ℝ) ^ Q * t = t + j) ∧ ∀ i, (Bit (φ + l) (2 ^ i * t) ↔ code (i % d)) := by
  classical
  obtain ⟨S, hcard, hS⟩ := card_fixed (c := c₀) hd fun p hp h => by
    have := hrep p hp; rw [h, norm_one] at this; exact lt_irrefl _ this
  have hray : ∀ p ∈ S, ∃ (t : ℝ) (M : ℕ), 1 ≤ M ∧ (∃ j : ℤ, (2 : ℝ) ^ M * t = t + j) ∧ Lands c₀ t p := fun p hp =>
    exists_ray_lands_of_repelling hc ((hS p).1 hp) (hrep p ((hS p).1 hp))
  choose! T M hM hT hl using hray
  set Q := d * ∏ p ∈ S, M p with hQ
  have hprod : 1 ≤ ∏ p ∈ S, M p := Finset.one_le_prod fun p hp => hM p hp
  have hQ1 : 1 ≤ Q := Nat.mul_pos hd hprod
  have hTQ : ∀ p ∈ S, ∃ j : ℤ, (2 : ℝ) ^ Q * T p = T p + j := fun p hp => by
    obtain ⟨k, hk⟩ : M p ∣ Q := (Finset.dvd_prod_of_mem M hp).mul_left d
    rw [hk]; exact exists_period_mul (hT p hp) k
  have hrQ : ∀ p ∈ S, 1 < ‖deriv ((fc c₀)^[Q]) p‖ := fun p hp => by
    rw [hQ, norm_deriv_iterate_mul ((hS p).1 hp), norm_pow]
    exact one_lt_pow₀ (hrep p ((hS p).1 hp)) (by omega)
  have ev1 : ∀ᶠ c in 𝓝 c₀, ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → ∀ φ r : ℝ, 1 < r → paraRay φ r = c → ¬ ∀ i : ℕ, SameHalf φ (2 ^ i * T p) (2 ^ i * T p') := by
    refine (Finset.eventually_all _).2 fun p hp => (Finset.eventually_all _).2 fun p' hp' => ?_
    by_cases h : p = p'
    · exact Eventually.of_forall fun c hne => (hne h).elim
    obtain ⟨j, hj⟩ := hTQ p hp
    obtain ⟨j', hj'⟩ := hTQ p' hp'
    exact (eventually_not_sameHalf_periodic hc hQ1 hj hj' (hl p hp) (hl p' hp') (hrQ p hp) (hrQ p' hp') h).mono fun c h _ => h
  have ev2 : ∀ᶠ c in 𝓝 c₀, ∀ p ∈ S, ∀ φ r : ℝ, 1 < r → Irrational φ → paraRay φ r = c → ∀ i, (Bit φ (2 ^ i * T p) ↔ Bit φ (2 ^ i * (2 ^ d * T p))) := by
    refine (Finset.eventually_all _).2 fun p hp => ?_
    obtain ⟨j, hj⟩ := hTQ p hp
    have h1 := (hl p hp).iterate hc d
    rw [(hS p).1 hp] at h1
    exact eventually_bit_iff hc hQ1 ⟨j, hj⟩ ⟨2 ^ d * j, by push_cast; linear_combination (2 : ℝ) ^ d * hj⟩ (hl p hp) h1 (hrQ p hp)
  obtain ⟨φ₀, r, hr, hφ₀, ⟨h1, h2⟩, h3⟩ := exists_irrational_ray hcl ((ev1.and ev2).and hU)
  refine ⟨φ₀, r, hr, hφ₀, h3, fun l code => ?_⟩
  set φ := φ₀ + l with hφl
  have hφ : Irrational φ := hφ₀.add_intCast l
  have hray : paraRay φ r = paraRay φ₀ r := paraRay_add_int _ _ hr
  -- the code has the period `d`
  have hmod : ∀ p ∈ S, ∀ i, (Bit φ (2 ^ i * T p) ↔ Bit φ (2 ^ (i % d) * T p)) := by
    intro p hp i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rcases lt_or_ge i d with h | h
      · rw [Nat.mod_eq_of_lt h]
      · have e : (2 : ℝ) ^ i * T p = 2 ^ (i - d) * (2 ^ d * T p) := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
        rw [e, ← h2 p hp φ r hr hφ hray, ih (i - d) (by omega), Nat.mod_eq_sub_mod h]
  let cd : S → (Fin d → Bool) := fun p j => decide (Bit φ (2 ^ (j : ℕ) * T p))
  have hinj : Function.Injective cd := by
    intro p p' e
    by_contra hne
    refine h1 p p.2 p' p'.2 (fun h => hne (Subtype.ext h)) φ r hr hray fun i => ?_
    rw [sameHalf_iff (Gen.of_irrational hφ hQ1 (hTQ p p.2) i) (Gen.of_irrational hφ hQ1 (hTQ p' p'.2) i), hmod p p.2, hmod p' p'.2]
    have := congrFun e ⟨i % d, Nat.mod_lt _ hd⟩
    simpa [cd] using this
  have hsurj : Function.Surjective cd := ((Fintype.bijective_iff_injective_and_card cd).2 ⟨hinj, by simp [hcard]⟩).2
  obtain ⟨p, hp⟩ := hsurj fun j => decide (code j)
  refine ⟨p, T p, Q, (hS p).1 p.2, hl p p.2, hQ1, hTQ p p.2, fun i => ?_⟩
  rw [hmod p p.2]
  have := congrFun hp ⟨i % d, Nat.mod_lt _ hd⟩
  simpa [cd] using this

end

end MLC.Quadratic
