import Mlc.Research.AngleSeparation
import Mlc.Research.ExteriorItinerary
import Mlc.Research.OneCell

/-!
# At a Misiurewicz parameter: one itinerary, one landing point

Let `0` be not periodic for `f_c` and let the ray `θ` land at `c`, with `2^k θ` of period `p` (`RayAtValue`). The rays `θ/2`, `θ/2 + 1/2` land at `0`, and the
bit of an angle says on which side of them its ray lands.

* `RayAtValue.landing_eq_periodic`: periodic rays with one itinerary land together. The parameters `R_θ(r)` tend to `c`, the rays continue to
  them, and `landing_eq_of_itineraries` applies there.
* **`RayAtValue.landing_eq`**: the same for all rays with finite orbits, by pull-back.
* **`RayAtValue.same_of_lands`**: the converse, for a point that does not fall on `0`.
* `RayAtValue.prep`: the itinerary of `θ` is different from those of `2^n θ`, `n ≥ 1`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

open Itin

noncomputable section

variable {c : ℂ} {θ : ℝ} {k p : ℕ}

/-- The critical point is not periodic, and the ray `θ`, periodic after `k` steps, lands at the critical value. -/
structure RayAtValue (c : ℂ) (θ : ℝ) (k p : ℕ) : Prop where
  mem : c ∈ MandelbrotSet
  hp : 1 ≤ p
  per : Cong (2 ^ p * (2 ^ k * θ)) (2 ^ k * θ)
  lands : Lands c θ c
  nonper : ∀ n : ℕ, 1 ≤ n → (fc c)^[n] 0 ≠ 0

lemma Lands.cong {x y : ℝ} {z : ℂ} (h : Lands c x z) (hxy : Cong x y) : Lands c y z := by
  obtain ⟨m, hm⟩ := hxy.symm; exact tendsto_dynRay_add_int m hm h

/-- A ray with a finite orbit lands. -/
lemma lands_of_finOrb (hc : c ∈ MandelbrotSet) {x : ℝ} (h : FinOrb x) : Lands c x (lp c x) := by
  obtain ⟨k, p, hp, m, hm⟩ := h
  exact exists_lands_of_per (N := k) hc hp ⟨m, by rw [← hm]; ring⟩

namespace RayAtValue

variable (H : RayAtValue c θ k p)
include H

lemma iter_ne (j : ℕ) : (fc c)^[j] c ≠ 0 := fun h => H.nonper (j + 1) (by omega) (by
  rw [Function.iterate_succ_apply, fc_zero_eq]; exact h)

lemma value_ne (n : ℕ) (hn : 1 ≤ n) : (fc c)^[n] c ≠ c := fun h => by
  refine H.nonper n hn ?_
  have h1 : fc c ((fc c)^[n] 0) = fc c 0 := by
    rw [← Function.iterate_succ_apply' (fc c), Function.iterate_succ_apply, fc_zero_eq]; exact h
  rcases fc_eq_fc_iff.1 h1 with e | e
  · exact e
  · simpa using e

lemma falls : (fc c)^[k + p] c = (fc c)^[k] c := by
  have h1 := (H.lands.iterate H.mem k).iterate H.mem p
  rw [add_comm, Function.iterate_add_apply]
  exact tendsto_nhds_unique (h1.cong H.per) (H.lands.iterate H.mem k)

/-- Periodic points do not fall on `0`. -/
lemma periodic_ne {z : ℂ} {q : ℕ} (hq : 1 ≤ q) (hz : (fc c)^[q] z = z) (j : ℕ) : (fc c)^[j] z ≠ 0 := fun h => by
  refine H.nonper q hq ?_
  rw [← h, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hz]

/-- Periodic points are repelling landing points. -/
lemma landing_rep {x : ℝ} {q : ℕ} (hq : 1 ≤ q) (hx : Cong (2 ^ q * x) x) :
    Lands c x (lp c x) ∧ (fc c)^[q] (lp c x) = lp c x ∧ 1 < ‖deriv ((fc c)^[q]) (lp c x)‖ := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨z, h1, h2, h3⟩ := exists_landing_repelling_of_preperiodic H.mem H.hp H.falls hq hm
  rw [h1.lp_eq]; exact ⟨h1, h2, h3⟩

lemma finOrb : FinOrb θ := ⟨k, p, H.hp, by
  have := H.per; rwa [← mul_assoc, ← pow_add, add_comm p k] at this⟩

lemma off : Off θ θ := fun n m e => H.value_ne (n + 1) (by omega)
  (tendsto_nhds_unique ((H.lands.iterate H.mem (n + 1)).cong ⟨m, e⟩) H.lands)

/-- A ray with a finite orbit, whose double lands at `c`, lands at `0`. -/
lemma lands_zero {x : ℝ} (hx : Cong (2 * x) θ) : Lands c x 0 := by
  have hf : FinOrb x := by
    obtain ⟨k, p, hp, h⟩ := H.finOrb
    refine ⟨k + 1, p, hp, ?_⟩
    have h1 := ((hx.mul_pow (k + p)).trans h).trans (hx.mul_pow k).symm
    rwa [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_succ, show k + p + 1 = k + 1 + p by ring] at h1
  have h1 := lands_of_finOrb H.mem hf
  have e := tendsto_nhds_unique (Lands.cong (tendsto_dynRay_double H.mem h1) hx) H.lands
  have h0 : lp c x = 0 := by
    rw [fc_eq] at e
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linear_combination e)
  rwa [h0] at h1

lemma lands_half : Lands c (θ / 2) 0 ∧ Lands c (θ / 2 + 1 / 2) 0 :=
  ⟨H.lands_zero ⟨0, by push_cast; ring⟩, H.lands_zero ⟨1, by push_cast; ring⟩⟩

/-- The side of a landing point is given by the bit. -/
lemma side_of_bit {x : ℝ} {z : ℂ} (ho : Off θ x) (hz : Lands c x z) (h0 : z ≠ 0) :
    (bit θ x = 0 → PtSide (psiU c) (θ / 2) (θ / 2 + 1 / 2) 0 z) ∧ (bit θ x = 1 → PtSide (psiU c) (θ / 2 + 1 / 2) (θ / 2 + 1) 0 z) := by
  have hψ := isInvBottcher_psiU H.mem
  obtain ⟨l₁, l₂⟩ := H.lands_half
  have h1 : (⌊2 * x - θ⌋ : ℝ) < 2 * x - θ := lt_of_le_of_ne (Int.floor_le _) (ho.cast_ne _).symm
  have h2 := Int.lt_floor_add_one (2 * x - θ)
  have hz' : Tendsto (extRay (psiU c) (x + ((-(⌊2 * x - θ⌋ / 2) : ℤ) : ℝ))) (𝓝[>] 0) (𝓝 z) :=
    tendsto_extRay_of_dynRay (hz.cong (cong_add_int _ _).symm)
  constructor <;> intro hb
  · have e : ⌊2 * x - θ⌋ = 2 * (⌊2 * x - θ⌋ / 2) := by unfold bit at hb; omega
    have e' : (⌊2 * x - θ⌋ : ℝ) = 2 * ((⌊2 * x - θ⌋ / 2 : ℤ) : ℝ) := by exact_mod_cast e
    exact hψ.ptSide_of_landing (by linarith) (tendsto_extRay_of_dynRay l₁) (by push_cast; linarith) (by push_cast; linarith) hz' h0
  · have e : ⌊2 * x - θ⌋ = 2 * (⌊2 * x - θ⌋ / 2) + 1 := by unfold bit at hb; omega
    have e' : (⌊2 * x - θ⌋ : ℝ) = 2 * ((⌊2 * x - θ⌋ / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast e
    exact hψ.ptSide_of_landing (by linarith) (tendsto_extRay_of_dynRay l₂) (by push_cast; linarith) (by push_cast; linarith) hz' h0

lemma sides_disjoint {z : ℂ} (h1 : PtSide (psiU c) (θ / 2) (θ / 2 + 1 / 2) 0 z) (h2 : PtSide (psiU c) (θ / 2 + 1 / 2) (θ / 2 + 1) 0 z) : False :=
  not_side_opposite H.mem (by linarith) (by linarith) H.lands_half.1 H.lands_half.2 h1 h2

omit H in
lemma bit_cases (θ x : ℝ) : bit θ x = 0 ∨ bit θ x = 1 := by unfold bit; omega

lemma bit_eq_of_lands {x y : ℝ} {z : ℂ} (hx : Off θ x) (hy : Off θ y) (h1 : Lands c x z) (h2 : Lands c y z) (h0 : z ≠ 0) :
    bit θ x = bit θ y := by
  obtain ⟨a0, a1⟩ := H.side_of_bit hx h1 h0
  obtain ⟨b0, b1⟩ := H.side_of_bit hy h2 h0
  rcases bit_cases θ x with e | e <;> rcases bit_cases θ y with e' | e'
  · rw [e, e']
  · exact (H.sides_disjoint (a0 e) (b1 e')).elim
  · exact (H.sides_disjoint (b0 e') (a1 e)).elim
  · rw [e, e']

/-- **One landing point, one itinerary**, if the point does not fall on `0`. -/
theorem same_of_lands {x y : ℝ} {z : ℂ} (hx : Off θ x) (hy : Off θ y) (h1 : Lands c x z) (h2 : Lands c y z)
    (h0 : ∀ n, (fc c)^[n] z ≠ 0) : Same θ x y := fun n =>
  H.bit_eq_of_lands (hx.mul_pow n) (hy.mul_pow n) (h1.iterate H.mem n) (h2.iterate H.mem n) (h0 n)

/-- The parameter ray `θ` lands at `c`. -/
lemma paraRay_lands : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c) := by
  obtain ⟨m, hm⟩ := H.per
  obtain ⟨h1, -, h3⟩ := H.landing_rep H.hp H.per
  refine paraRay_lands_of_dynRay_lands H.mem H.hp hm H.lands ?_ fun h0 => ?_
  · rwa [h1.lp_eq.symm.trans (H.lands.iterate H.mem k).lp_eq] at h3
  · obtain ⟨j, -, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c c _).1 h0
    exact H.iter_ne j h0

/-- **Periodic rays with one itinerary land together.** -/
theorem landing_eq_periodic {t t' : ℝ} {q : ℕ} (hq : 1 ≤ q) (ht : Cong (2 ^ q * t) t) (ht' : Cong (2 ^ q * t') t') (hs : Same θ t t') :
    lp c t' = lp c t := by
  -- the lifts of the images into `[θ/2, θ/2 + 1)`
  let L : ℝ → ℝ := fun x => x + ((-⌊x - θ / 2⌋ : ℤ) : ℝ)
  have hL : ∀ x, Cong (L x) x := fun x => cong_add_int _ _
  have hLper : ∀ {x : ℝ}, Cong (2 ^ q * x) x → ∀ i : ℕ, Cong (2 ^ q * L (2 ^ i * x)) (L (2 ^ i * x)) := fun {x} hx i => by
    have h1 := ((hL (2 ^ i * x)).mul_pow q).trans (Cong.trans ⟨0, by push_cast; ring⟩ (hx.mul_pow i))
    exact h1.trans (hL _).symm
  let ϑ : ℕ → ℝ := fun i => if i < q then L (2 ^ i * t) else L (2 ^ (i - q) * t')
  let σ : ℕ → ℕ := fun i => if i < q then (i + 1) % q else q + (i - q + 1) % q
  have hmod : ∀ j, j % q < q := fun j => Nat.mod_lt _ hq
  have hσ : ∀ i < q + q, σ i < q + q := fun i _ => by
    simp only [σ]; split_ifs
    · linarith [hmod (i + 1)]
    · linarith [hmod (i - q + 1)]
  have hϑper : ∀ i, Cong (2 ^ q * ϑ i) (ϑ i) := fun i => by
    simp only [ϑ]; split_ifs
    · exact hLper ht i
    · exact hLper ht' _
  have hZ : ∀ i < q + q, fc c (lp c (ϑ i)) = lp c (ϑ (σ i)) := by
    have key : ∀ {x : ℝ}, Cong (2 ^ q * x) x → ∀ i : ℕ, i < q → fc c (lp c (L (2 ^ i * x))) = lp c (L (2 ^ ((i + 1) % q) * x)) := by
      intro x hx i hi
      have h1 := tendsto_dynRay_double H.mem (H.landing_rep hq (hLper hx i)).1
      refine (Lands.lp_eq (Lands.cong h1 ?_)).symm
      refine Cong.trans ?_ (hL _).symm
      have h2 := (hL (2 ^ i * x)).two_mul
      rw [← mul_assoc, ← pow_succ'] at h2
      rcases (show i + 1 ≤ q by omega).lt_or_eq with h | h
      · rwa [Nat.mod_eq_of_lt h]
      · rw [h] at h2 ⊢
        rw [Nat.mod_self, pow_zero, one_mul]; exact h2.trans hx
    intro i hi
    simp only [ϑ, σ]
    by_cases h : i < q
    · simp only [h, ite_true, hmod]; exact key ht i h
    · have h1 : ¬ q + (i - q + 1) % q < q := by omega
      simp only [h, h1, ite_false, Nat.add_sub_cancel_left]; exact key ht' _ (by omega)
  have hev := eventually_continued_points H.mem hq hσ (ϑ := ϑ) (Z := fun i => lp c (ϑ i)) (fun i _ => hϑper i)
    (fun i _ => (H.landing_rep hq (hϑper i)).1) (fun i _ => (H.landing_rep hq (hϑper i)).2.2) hZ
  obtain ⟨r, ⟨E, w, hE, hiff⟩, hr⟩ := ((H.paraRay_lands.eventually hev).and self_mem_nhdsWithin).exists
  have hr1 : (1 : ℝ) < r := hr
  -- the shifts into `(θ/2, θ/2 + 1/2)`
  let κ : ℝ → ℝ := fun x => if bit θ x = 0 then 0 else -(1 / 2)
  have hκ : ∀ x, κ x = 0 ∨ κ x = 1 / 2 ∨ κ x = -(1 / 2) := fun x => by simp only [κ]; split_ifs <;> simp
  have hside : ∀ {x : ℝ}, Off θ x → θ / 2 < L x + κ (L x) ∧ L x + κ (L x) < θ / 2 + 1 / 2 := by
    intro x hx
    have ho := (hx.cong (hL x).symm)
    have h1 : θ / 2 ≤ L x := by simp only [L]; push_cast; linarith [Int.floor_le (x - θ / 2)]
    have h2 : L x < θ / 2 + 1 := by simp only [L]; push_cast; linarith [Int.lt_floor_add_one (x - θ / 2)]
    have n0 := ho.cast_ne 0
    have n1 := ho.cast_ne 1
    push_cast at n0 n1
    have h1' : θ / 2 < L x := lt_of_le_of_ne h1 fun e => n0 (by linarith)
    rcases lt_or_ge (L x) (θ / 2 + 1 / 2) with h | h
    · have hf : ⌊2 * L x - θ⌋ = 0 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hb : bit θ (L x) = 0 := by unfold bit; rw [hf]; rfl
      simp only [κ, hb, ite_true, add_zero]; exact ⟨h1', h⟩
    · have h' : θ / 2 + 1 / 2 < L x := lt_of_le_of_ne h fun e => n1 (by linarith)
      have hf : ⌊2 * L x - θ⌋ = 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      have hb : bit θ (L x) = 1 := by unfold bit; rw [hf]; rfl
      simp only [κ, hb, one_ne_zero, ite_false]; exact ⟨by linarith, by linarith⟩
  have ot := off_of_periodic H.off hq ht
  have ot' := off_of_periodic H.off hq ht'
  have hr' : ∀ i < q + q, ContRay (paraRay θ r) (ϑ i) (E i) (w i) := fun i hi => by
    obtain ⟨h1, h2, h3, h4, -⟩ := hE i hi; exact ⟨h1, h2, h3, h4⟩
  have e1 : ∀ j, ϑ (j % q) = L (2 ^ (j % q) * t) := fun j => by simp only [ϑ, hmod, ite_true]
  have e2 : ∀ j, ϑ (q + j % q) = L (2 ^ (j % q) * t') := fun j => by
    simp only [ϑ, show ¬ q + j % q < q by omega, ite_false, Nat.add_sub_cancel_left]
  have hb : ∀ j, κ (ϑ (q + j % q)) = κ (ϑ (j % q)) := fun j => by
    have : bit θ (ϑ (q + j % q)) = bit θ (ϑ (j % q)) := by
      rw [e1, e2, (hL _).bit, (hL _).bit]; exact (hs _).symm
    simp only [κ, this]
  have key := landing_eq_of_itineraries hr1 rfl (N := q) (ϑ := fun j => ϑ (j % q)) (κ := fun j => κ (ϑ (j % q))) (ϑ' := fun j => ϑ (q + j % q))
    (κ' := fun j => κ (ϑ (q + j % q))) (E := fun j => E (j % q)) (E' := fun j => E (q + j % q)) (z := fun j => w (j % q))
    (z' := fun j => w (q + j % q)) (fun j => hr' _ (by have := hmod j; omega)) (fun j => hr' _ (by have := hmod j; omega))
    (fun j => hκ _) (fun j => hκ _) (fun j => by rw [e1]; exact hside (ot.mul_pow _)) (fun j => by rw [e2]; exact hside (ot'.mul_pow _))
    (fun j => by
      show fc _ (w (j % q)) = w ((j + 1) % q)
      rw [(hE _ (by have := hmod j; omega)).2.2.2.2.2.2]
      simp only [σ, hmod, ite_true, Nat.mod_add_mod])
    (fun j => by
      show fc _ (w (q + j % q)) = w (q + (j + 1) % q)
      rw [(hE _ (by have := hmod j; omega)).2.2.2.2.2.2]
      simp only [σ, show ¬ q + j % q < q by omega, ite_false, Nat.add_sub_cancel_left, Nat.mod_add_mod])
    (by simp) (by simp) (fun j => by simp only [hb]) (by simpa using (hE 0 (by omega)).2.2.2.2.2.1)
  simp only [Nat.zero_mod, add_zero] at key
  have h1 := (hiff q (by omega) 0 (by omega)).1 key
  have h2 : Cong (ϑ q) t' := by simpa [ϑ] using hL t'
  have h3 : Cong (ϑ 0) t := by
    have h0 : 0 < q := hq
    simpa [ϑ, h0] using hL t
  rw [((H.landing_rep hq (hϑper q)).1.cong h2).lp_eq, ((H.landing_rep hq (hϑper 0)).1.cong h3).lp_eq]
  exact h1

/-- **Rays with one itinerary land together**, if their orbits are finite. -/
theorem landing_eq {a b : ℝ} (ha : FinOrb a) (hb : FinOrb b) (oa : Off θ a) (ob : Off θ b) (hs : Same θ a b) : lp c b = lp c a := by
  obtain ⟨i, r, hr, h1⟩ := ha
  obtain ⟨j, s, hs', h2⟩ := hb
  -- a common preperiod and a common period
  have hper : ∀ {x : ℝ} {i r : ℕ}, Cong (2 ^ (i + r) * x) (2 ^ i * x) → ∀ n l, Cong (2 ^ (r * l) * (2 ^ (n + i) * x)) (2 ^ (n + i) * x) := by
    intro x i r h n l
    refine Cong.per_pow ?_ l
    have := h.mul_pow n
    rwa [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, show n + (i + r) = r + (n + i) by ring, pow_add, mul_assoc] at this
  have key : ∀ n : ℕ, ∀ a b : ℝ, Off θ a → Off θ b → Same θ a b → Cong (2 ^ (r * s) * (2 ^ n * a)) (2 ^ n * a) →
      Cong (2 ^ (r * s) * (2 ^ n * b)) (2 ^ n * b) → lp c b = lp c a := by
    have hrs : 1 ≤ r * s := Nat.mul_pos hr hs'
    have hfin : ∀ {n : ℕ} {x : ℝ}, Cong (2 ^ (r * s) * (2 ^ n * x)) (2 ^ n * x) → FinOrb x := fun {n x} h =>
      ⟨n, r * s, hrs, by rwa [← mul_assoc, ← pow_add, add_comm] at h⟩
    intro n
    induction n with
    | zero => intro a b _ _ hs h1 h2; exact H.landing_eq_periodic hrs (by simpa using h1) (by simpa using h2) hs
    | succ n ih =>
      intro a b oa ob hs h1 h2
      have la := lands_of_finOrb H.mem (hfin h1)
      have lb := lands_of_finOrb H.mem (hfin h2)
      have h := ih (2 * a) (2 * b) oa.two_mul ob.two_mul hs.two_mul (by rwa [← mul_assoc (2 ^ n : ℝ), ← pow_succ])
        (by rwa [← mul_assoc (2 ^ n : ℝ), ← pow_succ])
      rw [Lands.lp_eq (tendsto_dynRay_double H.mem la), Lands.lp_eq (tendsto_dynRay_double H.mem lb)] at h
      rcases fc_eq_fc_iff.1 h with e | e
      · exact e
      · by_cases h0 : lp c a = 0
        · rw [e, h0, neg_zero]
        · exfalso
          have hb0 : lp c b ≠ 0 := by rw [e]; exact neg_ne_zero.2 h0
          obtain ⟨a0, a1⟩ := H.side_of_bit oa la h0
          obtain ⟨b0, b1⟩ := H.side_of_bit ob lb hb0
          have hbit : bit θ a = bit θ b := by simpa using hs 0
          rw [e] at b0 b1
          have hψ := isInvBottcher_psiU H.mem
          rcases bit_cases θ a with g | g
          · have h3 := (a0 g).neg hψ H.mem
            rw [neg_zero, show θ / 2 + 1 / 2 + 1 / 2 = θ / 2 + 1 by ring] at h3
            exact H.sides_disjoint (b0 (hbit ▸ g)) h3
          · have h3 := ((a1 g).neg hψ H.mem).add_int (-1)
            rw [neg_zero, show θ / 2 + 1 / 2 + 1 / 2 + ((-1 : ℤ) : ℝ) = θ / 2 by push_cast; ring,
              show θ / 2 + 1 + 1 / 2 + ((-1 : ℤ) : ℝ) = θ / 2 + 1 / 2 by push_cast; ring] at h3
            exact H.sides_disjoint h3 (b1 (hbit ▸ g))
  refine key (i + j) a b oa ob hs ?_ ?_
  · have := hper h1 j s; rwa [add_comm j i] at this
  · have := hper h2 i r; rwa [mul_comm s r] at this

/-- The itinerary of `θ` is different from those of the later angles of its orbit. -/
theorem prep : Prep θ := by
  refine ⟨H.finOrb, fun n hn hs => H.value_ne n hn ?_⟩
  have hf : FinOrb (2 ^ n * θ) := by
    obtain ⟨k, p, hp, h⟩ := H.finOrb
    refine ⟨k, p, hp, ?_⟩
    have := h.mul_pow n
    rwa [← mul_assoc, ← mul_assoc, mul_comm _ ((2 : ℝ) ^ (k + p)), mul_comm _ ((2 : ℝ) ^ k), mul_assoc, mul_assoc] at this
  have := H.landing_eq hf H.finOrb (H.off.mul_pow n) H.off hs
  rwa [H.lands.lp_eq, (H.lands.iterate H.mem n).lp_eq, eq_comm] at this

/-- The landing point of a periodic ray that does not have the itinerary of a `2^n θ` is not on the critical orbit. -/
lemma orbit_ne {t : ℝ} {q : ℕ} (hq : 1 ≤ q) (ht : Cong (2 ^ q * t) t) (hn : ∀ n : ℕ, ¬ Same θ t (2 ^ n * θ)) (j : ℕ) :
    (fc c)^[j] c ≠ lp c t := fun e => by
  obtain ⟨h1, h2, -⟩ := H.landing_rep hq ht
  have h3 := H.lands.iterate H.mem j
  rw [e] at h3
  exact hn j (H.same_of_lands (off_of_periodic H.off hq ht) (H.off.mul_pow j) h1 h3 (H.periodic_ne hq h2))

/-- A point that falls on such a landing point does not meet `0`. -/
lemma deriv_ne {t : ℝ} {q : ℕ} (hq : 1 ≤ q) (ht : Cong (2 ^ q * t) t) (hn : ∀ n : ℕ, ¬ Same θ t (2 ^ n * θ)) {m : ℕ} {v : ℂ}
    (hv : (fc c)^[m] v = lp c t) : deriv ((fc c)^[m]) v ≠ 0 := fun h0 => by
  obtain ⟨j, hj, h1⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 h0
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [show j + i + 1 = i + (j + 1) by ring, Function.iterate_add_apply, Function.iterate_succ_apply', h1, fc_zero_eq] at hv
  exact H.orbit_ne hq ht hn i hv

end RayAtValue

end

end MLC.Quadratic
