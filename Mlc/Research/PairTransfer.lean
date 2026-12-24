import Mlc.Research.CharacteristicPair
import Mlc.Research.ExteriorItinerary
import Mlc.Research.OuterFibre

/-!
# A characteristic pair of angles gives a wake with its data

Let `a < b < a + 1` be angles with the preperiod `k` and the period `p`, such that no image of `a`, `b` is in `(a, b)`, and such that for `a < φ < b`
the angles `2^i a`, `2^i b` are in one half of the circle cut by `φ/2`, `φ/2 + 1/2`, for every `i` (`PairAngles`). By `exists_charPair` and
`sameHalf_of_side` every pair of rational rays of one map `f_{c₀}` that lands together on a repelling cycle has such a pair among its images.

* `exists_paraRay_of_not_goodRay`: if the ray `θ` of `f_c`, `c ∈ M`, does not fall on a repelling cycle, or if its landing point falls on `c`, then a
  parameter ray `2^j θ` lands at `c`. So this happens only for finitely many `c`, and never in a wake `(a, b)` with `OffSector a b`.
* `eventually_not_sameHalf`: let the rays `a`, `b` of `f_d`, `d ∈ M`, land at different points. For `c = R_ξ(r) ∉ M` near `d` the images of `a` and `b` are
  not all in one half of the circle cut by `ξ/2`, `ξ/2 + 1/2`.
* `eventually_sideOn_iff`: so "the rays `a`, `b` land together, with `c` inside, or `c ∉ M` is in the sector `(a, b)`" is locally constant in `c`.
* **`PairAngles.land_together`**: the parameter rays `a`, `b` land at one point `y`.
* **`PairAngles.data_of_mem_wake`**: for **every** `c ∈ M` in the wake the rays `a`, `b` of `f_c` land together, on a repelling cycle in the end, with
  `c` inside.
* **`PairAngles.mem_wake_of_sideIn`**: conversely, a parameter with these data is in the wake.
* **`exists_wake_of_landing_pair`**: a pair of rational rays of `f_{c₀}` that land together on a repelling cycle gives a wake that contains `c₀`, with its data.

By hand: classical (Douady–Hubbard; Milnor, *Periodic orbits, external rays and the Mandelbrot set*). The proof here was not compared with theirs.
No improvement on the literature.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c d : ℂ} {a b θ : ℝ} {k p : ℕ}

/-! ## Rays that fall on a repelling cycle -/

/-- The ray `θ` lands at `w`, its image `2^k θ` at the repelling point `z`, and `w` does not fall on `c` in the first `k` steps. -/
structure TailRep (c : ℂ) (θ : ℝ) (k p : ℕ) (z w : ℂ) : Prop where
  tail : Lands c (2 ^ k * θ) z
  rep : 1 < ‖deriv ((fc c)^[p]) z‖
  land : Lands c θ w
  ne : ∀ j ≤ k, (fc c)^[j] w ≠ c

/-- The ray `θ` falls on a repelling cycle, and its landing point does not fall on `c`. -/
def GoodRay (c : ℂ) (θ : ℝ) (k p : ℕ) : Prop := ∃ z w, TailRep c θ k p z w

lemma TailRep.iterate_ne {z w : ℂ} (T : TailRep c θ k p z w) {j : ℕ} (hj : j < k) : (fc c)^[j] w ≠ 0 := fun h =>
  T.ne (j + 1) hj (by rw [Function.iterate_succ_apply', h, fc_zero_eq])

lemma TailRep.deriv_ne {z w : ℂ} (T : TailRep c θ k p z w) {i j : ℕ} (hij : i + j ≤ k) : deriv ((fc c)^[i]) ((fc c)^[j] w) ≠ 0 := fun h => by
  obtain ⟨l, hl, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 h
  rw [← Function.iterate_add_apply] at h0
  exact T.iterate_ne (by omega) h0

/-- **The exceptional parameters are landing points of parameter rays.** -/
theorem exists_paraRay_of_not_goodRay (hc : c ∈ MandelbrotSet) (hp : 1 ≤ p) {m : ℤ} (hm : (2 : ℝ) ^ p * (2 ^ k * θ) = 2 ^ k * θ + m)
    (h : ¬ GoodRay c θ k p) : ∃ j < k + p, Tendsto (paraRay (2 ^ j * θ)) (𝓝[>] 1) (𝓝 c) := by
  obtain ⟨z, hz, hfix, hge⟩ := dynRay_lands_periodic hc hp hm
  have hw := exists_lands_of_per (N := k) hc hp ⟨m, hm⟩
  rcases hge.eq_or_lt with h1 | h1
  · obtain ⟨j, hj, hl⟩ := exists_paraRay_lands_of_parabolic hc hp hm hz (dynRay_deriv_eq_one hc hp hm hz hfix h1.symm)
    exact ⟨j + k, by omega, by rwa [pow_add, mul_assoc]⟩
  · by_contra hno
    refine h ⟨z, _, hz, h1, hw, fun j hj e => hno ⟨j, by omega, ?_⟩⟩
    have l := hw.iterate hc j
    rw [e] at l
    have e2 : (2 : ℝ) ^ (k - j) * (2 ^ j * θ) = 2 ^ k * θ := by rw [← mul_assoc, ← pow_add]; congr 2; omega
    exact lands_of_dynRay hc hp (k := k - j) (by rw [e2]; exact hm) l (by rw [e2]; exact hz) h1

lemma finite_not_goodRay (hp : 1 ≤ p) {m : ℤ} (hm : (2 : ℝ) ^ p * (2 ^ k * θ) = 2 ^ k * θ + m) :
    {c | c ∈ MandelbrotSet ∧ ¬ GoodRay c θ k p}.Finite := by
  refine ((Finset.range (k + p)).finite_toSet.biUnion (t := fun j => {c | Tendsto (paraRay (2 ^ j * θ)) (𝓝[>] 1) (𝓝 c)}) fun j _ =>
    (show Set.Subsingleton _ from fun x hx y hy => tendsto_nhds_unique hx hy).finite).subset ?_
  rintro c ⟨hc, h⟩
  obtain ⟨j, hj, hl⟩ := exists_paraRay_of_not_goodRay hc hp hm h
  exact mem_biUnion (by simpa using hj) hl

/-! ## Outside `M`: rays that do not land together have different itineraries -/

lemma ContRay.add_int {E : ℝ → ℂ} {z : ℂ} (h : ContRay c θ E z) (l : ℤ) : ContRay c (θ + l) E z :=
  ⟨h.cont, h.lands, fun s hs => by rw [dynRay_angle, h.eq s hs], h.green⟩

/-- If the continued rays `x` and `y + 1/2` land together, `x` and `y` are in different halves. -/
lemma not_sameHalf_of_opposite {ξ r x y : ℝ} (hr : 1 < r) (hcξ : paraRay ξ r = c) {E E' : ℝ → ℂ} {z : ℂ} (hE : ContRay c x E z)
    (hE' : ContRay c (y + 1 / 2) E' z) : ¬ SameHalf ξ x y := by
  rintro ⟨k, l, κ, rfl | rfl, ⟨h1, h2⟩, h3, h4⟩
  · exact landing_ne_of_sides hr hcξ (hE.add_int k) (hE'.add_int l) (κ := -(1 / 2)) (Or.inr rfl) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ rfl
  · exact landing_ne_of_sides hr hcξ (hE'.add_int (l - 1)) (hE.add_int k) (κ := -(1 / 2)) (Or.inr rfl)
      ⟨by push_cast; linarith, by push_cast; linarith⟩ ⟨by linarith, by linarith⟩ rfl

/-- Periodic rays: different landing points, different itineraries outside `M`. -/
theorem eventually_not_sameHalf_periodic (hd : d ∈ MandelbrotSet) (hp : 1 ≤ p) {t t' : ℝ} {m m' : ℤ} (hm : (2 : ℝ) ^ p * t = t + m)
    (hm' : (2 : ℝ) ^ p * t' = t' + m') {z z' : ℂ} (hz : Lands d t z) (hz' : Lands d t' z') (hr : 1 < ‖deriv ((fc d)^[p]) z‖)
    (hr' : 1 < ‖deriv ((fc d)^[p]) z'‖) (hne : z ≠ z') :
    ∀ᶠ c in 𝓝 d, ∀ ξ r : ℝ, 1 < r → paraRay ξ r = c → ¬ ∀ i : ℕ, SameHalf ξ (2 ^ i * t) (2 ^ i * t') := by
  -- the images of a periodic ray
  have hper : ∀ {x : ℝ} {n : ℤ}, (2 : ℝ) ^ p * x = x + n → ∀ i : ℕ, (2 : ℝ) ^ p * (2 ^ i * x) = 2 ^ i * x + ((2 ^ i * n : ℤ) : ℝ) := fun h i => by
    push_cast; linear_combination (2 : ℝ) ^ i * h
  have hrep : ∀ {u : ℂ}, (fc d)^[p] u = u → 1 < ‖deriv ((fc d)^[p]) u‖ → ∀ i : ℕ, 1 < ‖deriv ((fc d)^[p]) ((fc d)^[i] u)‖ := by
    intro u hu h i
    rwa [deriv_iterate_cycle hp hu (fun h0 => by rw [h0, norm_zero] at h; linarith) i]
  have hfz := iterate_fixed_of_landing hd hm hz
  have hfz' := iterate_fixed_of_landing hd hm' hz'
  have hmod : ∀ j, j % p < p := fun j => Nat.mod_lt _ hp
  let ϑ : ℕ → ℝ := fun i => if i < p then 2 ^ i * t else 2 ^ (i - p) * t'
  let Z : ℕ → ℂ := fun i => if i < p then (fc d)^[i] z else (fc d)^[i - p] z'
  let σ : ℕ → ℕ := fun i => if i < p then (i + 1) % p else p + (i - p + 1) % p
  have hσ : ∀ i < p + p, σ i < p + p := fun i _ => by
    simp only [σ]; split_ifs
    · linarith [hmod (i + 1)]
    · linarith [hmod (i - p + 1)]
  have hstep : ∀ {u : ℂ}, (fc d)^[p] u = u → ∀ i < p, fc d ((fc d)^[i] u) = (fc d)^[(i + 1) % p] u := fun {u} hu i hi => by
    rw [← Function.iterate_succ_apply' (fc d)]
    rcases (show i + 1 ≤ p by omega).lt_or_eq with h | h
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.succ_eq_add_one, h, Nat.mod_self, hu]; rfl
  have hev := eventually_continued_points hd hp hσ (ϑ := ϑ) (Z := Z)
    (fun i _ => by simp only [ϑ]; split_ifs; exacts [⟨_, hper hm i⟩, ⟨_, hper hm' _⟩])
    (fun i _ => by simp only [ϑ, Z]; split_ifs; exacts [Lands.iterate hd hz i, Lands.iterate hd hz' _])
    (fun i _ => by simp only [Z]; split_ifs; exacts [hrep hfz hr i, hrep hfz' hr' _])
    (fun i hi => by
      simp only [Z, σ]
      by_cases h : i < p
      · simp only [h, hmod, ite_true]; exact hstep hfz i h
      · have h1 : ¬ p + (i - p + 1) % p < p := by omega
        simp only [h, h1, ite_false, Nat.add_sub_cancel_left]; exact hstep hfz' _ (by omega))
  filter_upwards [hev] with c ⟨E, w, hE, hiff⟩ ξ r hr1 hcξ hS
  choose K L κ hκ hx hy using hS
  have hp0 : 0 < p := hp
  have hC : ∀ i < p + p, ContRay c (ϑ i) (E i) (w i) := fun i hi => by
    obtain ⟨h1, h2, h3, h4, -⟩ := hE i hi; exact ⟨h1, h2, h3, h4⟩
  have e1 : ∀ j, ϑ (j % p) = 2 ^ (j % p) * t := fun j => by simp only [ϑ, hmod, ite_true]
  have e2 : ∀ j, ϑ (p + j % p) = 2 ^ (j % p) * t' := fun j => by
    simp only [ϑ, show ¬ p + j % p < p by omega, ite_false, Nat.add_sub_cancel_left]
  have hκ' : ∀ j, -κ j = 0 ∨ -κ j = 1 / 2 ∨ -κ j = -(1 / 2) := fun j => by
    rcases hκ j with h | h
    · exact Or.inl (by rw [h, neg_zero])
    · exact Or.inr (Or.inr (by rw [h]))
  have key := landing_eq_of_itineraries hr1 hcξ (N := p) (ϑ := fun j => ϑ (j % p) + K (j % p)) (κ := fun j => -κ (j % p))
    (ϑ' := fun j => ϑ (p + j % p) + L (j % p)) (κ' := fun j => -κ (j % p)) (E := fun j => E (j % p)) (E' := fun j => E (p + j % p))
    (z := fun j => w (j % p)) (z' := fun j => w (p + j % p))
    (fun j => (hC _ (by have := hmod j; omega)).add_int _) (fun j => (hC _ (by have := hmod j; omega)).add_int _)
    (fun j => hκ' _) (fun j => hκ' _) (fun j => by rw [e1]; exact hx _) (fun j => by rw [e2]; exact hy _)
    (fun j => by
      show fc _ (w (j % p)) = w ((j + 1) % p)
      rw [(hE _ (by have := hmod j; omega)).2.2.2.2.2.2]
      simp only [σ, hmod, ite_true, Nat.mod_add_mod])
    (fun j => by
      show fc _ (w (p + j % p)) = w (p + (j + 1) % p)
      rw [(hE _ (by have := hmod j; omega)).2.2.2.2.2.2]
      simp only [σ, show ¬ p + j % p < p by omega, ite_false, Nat.add_sub_cancel_left, Nat.mod_add_mod])
    (by simp) (by simp) (fun j => rfl) (by simpa using (hE 0 (by omega)).2.2.2.2.2.1)
  simp only [Nat.zero_mod, add_zero] at key
  have h1 := (hiff p (by omega) 0 (by omega)).1 key
  simp only [Z, lt_irrefl, hp0, ite_true, ite_false, Nat.sub_self, Function.iterate_zero, id] at h1
  exact hne h1.symm

/-- **Different landing points, different itineraries outside `M`.** -/
theorem eventually_not_sameHalf (hd : d ∈ MandelbrotSet) (hp : 1 ≤ p) {m m' : ℤ} (hm : (2 : ℝ) ^ p * (2 ^ k * a) = 2 ^ k * a + m)
    (hm' : (2 : ℝ) ^ p * (2 ^ k * b) = 2 ^ k * b + m') {z z' w w' : ℂ} (A : TailRep d a k p z w) (B : TailRep d b k p z' w') (hne : w ≠ w') :
    ∀ᶠ c in 𝓝 d, ∀ ξ r : ℝ, 1 < r → paraRay ξ r = c → ¬ ∀ i : ℕ, SameHalf ξ (2 ^ i * a) (2 ^ i * b) := by
  by_cases hz : z = z'
  swap
  · filter_upwards [eventually_not_sameHalf_periodic hd hp hm hm' A.tail B.tail A.rep B.rep hz] with c hc ξ r hr hcξ hS
    refine hc ξ r hr hcξ fun i => ?_
    rw [← mul_assoc, ← mul_assoc, ← pow_add]
    exact hS _
  subst hz
  have hk : (fc d)^[k] w = (fc d)^[k] w' := by
    rw [tendsto_nhds_unique (A.land.iterate hd k) A.tail, tendsto_nhds_unique (B.land.iterate hd k) B.tail]
  -- the last step at which the images are different
  obtain ⟨j, hj, h1, h2⟩ : ∃ j < k, (fc d)^[j] w ≠ (fc d)^[j] w' ∧ (fc d)^[j + 1] w = (fc d)^[j + 1] w' := by
    by_contra hno
    push Not at hno
    have : ∀ j ≤ k, (fc d)^[j] w ≠ (fc d)^[j] w' := fun j => by
      induction j with
      | zero => exact fun _ => hne
      | succ j ih => exact fun h => hno j (by omega) (ih (by omega))
    exact this k le_rfl hk
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h2
  have h3 := (fc_eq_fc_iff.1 h2).resolve_left h1
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 + j := ⟨k - j - 1, by omega⟩
  have la := A.land.iterate hd j
  have lb := (B.land.iterate hd j).add_half hd
  rw [← h3] at lb
  have e1 : (2 : ℝ) ^ (i + 1) * (2 ^ j * a) = 2 ^ (i + 1 + j) * a := by rw [pow_add _ (i + 1), mul_assoc]
  have e2 : (2 : ℝ) ^ (i + 1) * (2 ^ j * b + 1 / 2) = 2 ^ (i + 1 + j) * b + ((2 ^ i : ℤ) : ℝ) := by
    push_cast; rw [pow_add _ (i + 1), pow_succ]; ring
  have lt := B.tail.add_int (2 ^ i)
  rw [← e2] at lt
  obtain ⟨δ, hδ, s, -, H⟩ := exists_extended_pair hd (k := i + 1) hp (m1 := m) (m2 := m' + (2 ^ p - 1) * 2 ^ i) (by rw [e1]; exact hm)
    (by rw [e2]; push_cast; linear_combination hm') (by rw [e1]; exact A.tail) lt A.rep la lb (A.deriv_ne le_rfl) one_pos
  filter_upwards [ball_mem_nhds d hδ] with c hc ξ r hr hcξ hS
  obtain ⟨-, E, E', v, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := H c (by simpa [dist_eq_norm] using hc)
  exact not_sameHalf_of_opposite hr hcξ ⟨h1, h3, h5, h7⟩ ⟨h2, h4, h6, h8⟩ (hS j)

/-! ## The side is locally constant -/

/-- The angles of a characteristic pair. -/
structure PairAngles (a b : ℝ) (k p : ℕ) : Prop where
  hp : 1 ≤ p
  lt : a < b
  len : b < a + 1
  per₁ : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * a) = 2 ^ k * a + m
  per₂ : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * b) = 2 ^ k * b + m
  off : OffSector a b
  half : ∀ φ, a < φ → φ < b → ∀ i : ℕ, SameHalf φ (2 ^ i * a) (2 ^ i * b)

namespace PairAngles

variable (P : PairAngles a b k p)
include P

/-- The data of a pair of good rays that land together. -/
lemma sideData (hd : d ∈ MandelbrotSet) {z z' w : ℂ} (A : TailRep d a k p z w) (B : TailRep d b k p z' w) : SideData a b d := by
  obtain ⟨m, hm⟩ := P.per₁
  obtain ⟨m', hm'⟩ := P.per₂
  have e : z' = z := (tendsto_nhds_unique (B.land.iterate hd k) B.tail).symm.trans (tendsto_nhds_unique (A.land.iterate hd k) A.tail)
  exact ⟨z, w, k, p, m, m', P.hp, hm, hm', A.tail, e ▸ B.tail, A.rep, A.land, B.land, by simpa using A.deriv_ne (i := k) (j := 0) le_rfl,
    fun h => A.ne 0 (Nat.zero_le _) h.symm⟩

/-- **The side is locally constant at the good parameters of `M`.** -/
theorem eventually_sideOn_iff (hd : d ∈ MandelbrotSet) (hA : GoodRay d a k p) (hB : GoodRay d b k p) :
    ∀ᶠ c in 𝓝 d, (SideOn a b a b c ↔ SideOn a b a b d) := by
  obtain ⟨z, w, A⟩ := hA
  obtain ⟨z', w', B⟩ := hB
  obtain ⟨m, hm⟩ := P.per₁
  obtain ⟨m', hm'⟩ := P.per₂
  by_cases e : w = w'
  · subst e
    have hD := P.sideData hd A B
    rcases sideOn_cover_of_mem P.lt P.len hd hD with h | h
    · filter_upwards [sideOn_eventually_of_mem P.lt P.len (Or.inl ⟨rfl, rfl⟩) hd hD h] with c hc using ⟨fun _ => h, fun _ => hc⟩
    · filter_upwards [sideOn_eventually_of_mem P.lt P.len (Or.inr ⟨rfl, rfl⟩) hd hD h] with c hc
      exact ⟨fun h' => (sideOn_disjoint P.lt P.len h' hc).elim, fun h' => (sideOn_disjoint P.lt P.len h' h).elim⟩
  · have hno : ¬ SideOn a b a b d := fun h => by
      obtain ⟨v, -, -, h1, h2, -⟩ := (h.resolve_right fun h => h.1 hd).2
      exact e ((tendsto_nhds_unique A.land h1).trans (tendsto_nhds_unique h2 B.land))
    obtain ⟨δ, hδ, H⟩ := landing_together_locally_constant_preperiodic hd P.hp hm hm' A.tail B.tail A.rep B.rep A.land B.land fun h => (e h).elim
    filter_upwards [ball_mem_nhds d hδ, eventually_not_sameHalf hd P.hp hm hm' A B e] with c hc hS
    refine ⟨fun h => ?_, fun h => (hno h).elim⟩
    exfalso
    rcases h with ⟨hcM, v, -, -, h1, h2, -⟩ | ⟨hcM, ξ, r, hr, hcξ, l, hl1, hl2⟩
    · exact e ((H c hcM (by simpa [dist_eq_norm] using hc) v v h1 h2).1 rfl)
    · exact hS (ξ + l) r hr (by rw [paraRay_add_int ξ l hr, hcξ]) (P.half _ hl1 hl2)

/-- The side is locally constant outside `M`, off the two parameter rays. -/
lemma eventually_sideOn_iff_of_not_mem (hd : d ∉ MandelbrotSet) (h1 : ∀ r, 1 < r → paraRay a r ≠ d) (h2 : ∀ r, 1 < r → paraRay b r ≠ d) :
    ∀ᶠ c in 𝓝 d, (SideOn a b a b c ↔ SideOn a b a b d) := by
  have hoff : ∀ ξ r : ℝ, 1 < r → paraRay ξ r = d → ∀ m : ℤ, ξ ≠ a + m ∧ ξ ≠ b + m := fun ξ r hr e m =>
    ⟨fun e' => h1 r hr (by rw [← e, e']; exact (paraRay_add_int a m hr).symm),
      fun e' => h2 r hr (by rw [← e, e']; exact (paraRay_add_int b m hr).symm)⟩
  rcases sideOn_cover_of_not_mem P.lt P.len hd hoff with h | h
  · filter_upwards [sideOn_eventually_of_not_mem hd h] with c hc using ⟨fun _ => h, fun _ => hc⟩
  · filter_upwards [sideOn_eventually_of_not_mem hd h] with c hc
    exact ⟨fun h' => (sideOn_disjoint P.lt P.len h' hc).elim, fun h' => (sideOn_disjoint P.lt P.len h' h).elim⟩

omit P in
/-- A locally constant property on a preconnected set. -/
lemma forall_of_locally_constant {V : Set ℂ} (hV : IsPreconnected V) {S : ℂ → Prop} (h : ∀ x ∈ V, ∀ᶠ y in 𝓝 x, (S y ↔ S x)) {x : ℂ} (hx : x ∈ V)
    (hS : S x) : ∀ y ∈ V, S y := by
  have hdis : Disjoint (interior {y | S y}) (interior {y | ¬ S y}) := disjoint_left.2 fun y h1 h2 => interior_subset h2 (interior_subset h1)
  have hsub : V ⊆ interior {y | S y} ∪ interior {y | ¬ S y} := fun y hy => by
    by_cases hSy : S y
    · exact Or.inl (mem_interior_iff_mem_nhds.2 ((h y hy).mono fun z hz => hz.2 hSy))
    · exact Or.inr (mem_interior_iff_mem_nhds.2 ((h y hy).mono fun z hz h' => hSy (hz.1 h')))
  have := hV.subset_left_of_subset_union isOpen_interior isOpen_interior hdis hsub
    ⟨x, hx, mem_interior_iff_mem_nhds.2 ((h x hx).mono fun z hz => hz.2 hS)⟩
  exact fun y hy => interior_subset (this hy)

/-- The exceptional parameters. -/
lemma finite_exc : {c | c ∈ MandelbrotSet ∧ ¬ (GoodRay c a k p ∧ GoodRay c b k p)}.Finite := by
  obtain ⟨m, hm⟩ := P.per₁
  obtain ⟨m', hm'⟩ := P.per₂
  refine ((finite_not_goodRay P.hp hm).union (finite_not_goodRay P.hp hm')).subset fun c ⟨hc, h⟩ => ?_
  rw [not_and_or] at h
  exact h.imp (fun h => ⟨hc, h⟩) fun h => ⟨hc, h⟩

/-! ## The parameter rays -/

/-- **The parameter rays of a characteristic pair land together.** -/
theorem land_together : ∃ y, Tendsto (paraRay a) (𝓝[>] 1) (𝓝 y) ∧ Tendsto (paraRay b) (𝓝[>] 1) (𝓝 y) := by
  have h12 := P.lt
  have h21 := P.len
  obtain ⟨y, hy⟩ := exists_paraRay_landing_of_per P.hp P.per₁
  obtain ⟨y', hy'⟩ := exists_paraRay_landing_of_per P.hp P.per₂
  suffices h : y = y' from ⟨y, hy, h ▸ hy'⟩
  by_contra hne
  set F := {c | c ∈ MandelbrotSet ∧ ¬ (GoodRay c a k p ∧ GoodRay c b k p)} with hF
  have hFf : F.Finite := P.finite_exc
  set φ := (a + b) / 2 with hφ
  set φ' := (b + (a + 1)) / 2 with hφ'
  have i1 := not_exists_int_add_eq_of_lt h21 (x := φ) ⟨by linarith, by linarith⟩
  have i2 := not_exists_int_add_eq_of_lt' h12 (x := φ') ⟨by linarith, by linarith⟩
  have hab : ∀ l : ℤ, a ≠ b + l := fun l e => by
    have h1 : ((-1 : ℤ) : ℝ) < l := by push_cast; linarith
    have h2 : (l : ℝ) < (0 : ℤ) := by push_cast; linarith
    have h1 : -1 < l := by exact_mod_cast h1
    have h2 : l < 0 := by exact_mod_cast h2
    omega
  have hconn := isPreconnected_diff_two_paraRays isOpen_univ isPreconnected_univ hy hy' hab hne (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (mem_univ _) (mem_univ _) ⟨φ, 2, by norm_num, mem_univ _, i1.1, i1.2⟩ hFf
  have hpt : ∀ {ψ : ℝ}, (∀ l : ℤ, ψ ≠ a + l) → (∀ l : ℤ, ψ ≠ b + l) →
      paraRay ψ 2 ∈ univ \ (rayWithLanding (paraRay a) y ∪ rayWithLanding (paraRay b) y' ∪ F) := by
    rintro ψ e1 e2
    have h2 : (1 : ℝ) < 2 := by norm_num
    refine ⟨mem_univ _, ?_⟩
    rintro (((⟨r', hr', hrr⟩ | hz) | (⟨r', hr', hrr⟩ | hz)) | hz)
    · exact paraRay_ne_of_angle h2 hr' e1 hrr.symm
    · exact paraRay_mem h2 (by rw [hz]; exact mem_mandelbrot_of_tendsto hy)
    · exact paraRay_ne_of_angle h2 hr' e2 hrr.symm
    · exact paraRay_mem h2 (by rw [hz]; exact mem_mandelbrot_of_tendsto hy')
    · exact paraRay_mem h2 hz.1
  have hall := forall_of_locally_constant hconn (S := SideOn a b a b) (fun d hd => by
    by_cases hdM : d ∈ MandelbrotSet
    · have hg : GoodRay d a k p ∧ GoodRay d b k p := by
        by_contra h; exact hd.2 (Or.inr ⟨hdM, h⟩)
      exact P.eventually_sideOn_iff hdM hg.1 hg.2
    · exact P.eventually_sideOn_iff_of_not_mem hdM (fun r hr e => hd.2 (Or.inl (Or.inl (Or.inl ⟨r, hr, e⟩))))
        fun r hr e => hd.2 (Or.inl (Or.inr (Or.inl ⟨r, hr, e⟩)))) (hpt i1.1 i1.2)
    (Or.inr ⟨paraRay_mem (by norm_num), φ, 2, by norm_num, rfl, 0, by push_cast; linarith, by push_cast; linarith⟩) _ (hpt i2.1 i2.2)
  exact sideOn_disjoint h12 h21 hall
    (Or.inr ⟨paraRay_mem (by norm_num), φ', 2, by norm_num, rfl, 0, by push_cast; linarith, by push_cast; linarith⟩)

variable {y : ℂ} (h₁ : Tendsto (paraRay a) (𝓝[>] 1) (𝓝 y)) (h₂ : Tendsto (paraRay b) (𝓝[>] 1) (𝓝 y))
include h₁ h₂

/-- There are no exceptional parameters in the wake. -/
lemma good_of_mem_wake (hc : c ∈ MandelbrotSet) (hcW : c ∈ wake a b y) : GoodRay c a k p ∧ GoodRay c b k p := by
  obtain ⟨m, hm⟩ := P.per₁
  obtain ⟨m', hm'⟩ := P.per₂
  constructor <;> by_contra h
  · obtain ⟨j, -, hj⟩ := exists_paraRay_of_not_goodRay hc P.hp hm h
    exact not_mem_wake_of_not_sector h₁ h₂ P.lt P.len (fun l => (P.off j l).1) hj hcW
  · obtain ⟨j, -, hj⟩ := exists_paraRay_of_not_goodRay hc P.hp hm' h
    exact not_mem_wake_of_not_sector h₁ h₂ P.lt P.len (fun l => (P.off j l).2) hj hcW

/-- **The data over the whole wake.** -/
theorem data_of_mem_wake (hc : c ∈ MandelbrotSet) (hcW : c ∈ wake a b y) : SideIn a b a b c ∧ SideData a b c ∧ TailLands c a b k p := by
  have hoff : ∀ d ∈ wake a b y, (∀ r, 1 < r → paraRay a r ≠ d) ∧ ∀ r, 1 < r → paraRay b r ≠ d := fun d hd =>
    ⟨fun r hr e => wake_subset_compl hd (Or.inr ⟨r, hr, Or.inl e.symm⟩), fun r hr e => wake_subset_compl hd (Or.inr ⟨r, hr, Or.inr e.symm⟩)⟩
  have hS := forall_of_locally_constant isPreconnected_wake (S := SideOn a b a b) (fun d hd => by
    by_cases hdM : d ∈ MandelbrotSet
    · obtain ⟨g1, g2⟩ := P.good_of_mem_wake h₁ h₂ hdM hd
      exact P.eventually_sideOn_iff hdM g1 g2
    · exact P.eventually_sideOn_iff_of_not_mem hdM (hoff d hd).1 (hoff d hd).2) (midpoint_mem_wake P.lt P.len (mem_mandelbrot_of_tendsto h₁))
    (Or.inr ⟨paraRay_mem (by norm_num), (a + b) / 2, 2, by norm_num, rfl, 0, by push_cast; linarith [P.lt], by push_cast; linarith [P.lt]⟩) c hcW
  have hS := (hS.resolve_right fun h => h.1 hc).2
  obtain ⟨⟨z, w, A⟩, z', w', B⟩ := P.good_of_mem_wake h₁ h₂ hc hcW
  obtain ⟨v, -, -, l1, l2, -⟩ := id hS
  obtain rfl := tendsto_nhds_unique A.land l1
  obtain rfl := tendsto_nhds_unique B.land l2
  have e : z' = z := (tendsto_nhds_unique (B.land.iterate hc k) B.tail).symm.trans (tendsto_nhds_unique (A.land.iterate hc k) A.tail)
  exact ⟨hS, P.sideData hc A B, z, A.tail, e ▸ B.tail, A.rep⟩

/-- **A parameter with these data is in the wake.** -/
theorem mem_wake_of_sideIn (hc : c ∈ MandelbrotSet) (hA : GoodRay c a k p) (hB : GoodRay c b k p) (hS : SideIn a b a b c) : c ∈ wake a b y := by
  have hWo := isOpen_wake h₁ h₂
  set F := {c | c ∈ MandelbrotSet ∧ ¬ (GoodRay c a k p ∧ GoodRay c b k p)} with hF
  have hFf : F.Finite := P.finite_exc
  by_contra hcW
  have hcy : c ≠ y := by
    rintro rfl
    obtain ⟨z, w, A⟩ := hA
    obtain ⟨m, hm⟩ := P.per₁
    have := dynRay_lands_at_paraRay_landing P.hp (m := m) (by rw [add_comm, pow_add, mul_assoc]; exact hm) h₁ A.tail A.rep
    exact A.ne 0 (Nat.zero_le _) (tendsto_nhds_unique A.land this)
  have hcl : ∀ {x}, x ∈ MandelbrotSet → x ≠ y → x ∉ wake a b y → x ∉ closure (wake a b y) := fun {x} hx hxy hxW h =>
    hxy (frontier_wake_inter_mandelbrot h₁ h₂ ⟨⟨h, by rwa [hWo.interior_eq]⟩, hx⟩)
  set O : Set ℂ := {x | x ∉ closure (wake a b y) ∧ x ∉ F ∧ SideOn a b a b x} with hO
  have hOM : O ⊆ MandelbrotSet := fun x hx => by
    obtain ⟨h1, -, h3⟩ := hx
    rcases h3 with h | ⟨-, ξ, r, hr, rfl, l, hl1, hl2⟩
    · exact h.1
    · exact (h1 (subset_closure (paraSector_subset_wake P.lt P.len (mem_mandelbrot_of_tendsto h₁)
        ⟨(ξ + l, r), ⟨⟨hl1, hl2⟩, hr⟩, paraRay_add_int ξ l hr⟩))).elim
  have hgood : ∀ {x}, x ∈ MandelbrotSet → x ∉ F → GoodRay x a k p ∧ GoodRay x b k p := fun {x} hx h => by
    by_contra h'; exact h ⟨hx, h'⟩
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨g1, g2⟩ := hgood (hOM hx) hx.2.1
    filter_upwards [P.eventually_sideOn_iff (hOM hx) g1 g2, isClosed_closure.isOpen_compl.mem_nhds hx.1, hFf.isClosed.isOpen_compl.mem_nhds hx.2.1]
      with e h1 h2 h3 using ⟨h2, h3, h1.2 hx.2.2⟩
  have hfr : (frontier O).Finite := by
    refine (hFf.insert y).subset fun x hx => ?_
    rw [hOo.frontier_eq] at hx
    have hxM : x ∈ MandelbrotSet := isClosed_mandelbrot.closure_subset (closure_mono hOM hx.1)
    by_contra hcon
    rw [mem_insert_iff, not_or] at hcon
    have hxW : x ∉ wake a b y := fun h => by
      obtain ⟨e, he1, he2⟩ := mem_closure_iff.1 hx.1 _ hWo h
      exact he2.1 (subset_closure he1)
    obtain ⟨g1, g2⟩ := hgood hxM hcon.2
    obtain ⟨e, he1, he2⟩ := mem_closure_iff_nhds.1 hx.1 _ (P.eventually_sideOn_iff hxM g1 g2)
    exact hx.2 ⟨hcl hxM hcon.1 hxW, hcon.2, he1.1 he2.2.2⟩
  have h0 := eq_empty_of_finite_frontier hOo (isCompact_mandelbrot.isBounded.subset hOM) hfr
  have : c ∈ O := ⟨hcl hc hcy hcW, fun h => h.2 ⟨hA, hB⟩, Or.inl ⟨hc, hS⟩⟩
  rw [h0] at this
  exact this

end PairAngles

/-! ## A pair of rays of one map -/

/-- **A pair of rays of one map gives a wake.** Let the rays of two angles `u ≢ u'` with the preperiod `k` and the period `p` of `f_{c₀}`, `c₀ ∈ M`, land
together at `w`, and let them fall on a repelling cycle, with `c₀` and `0` not on the orbit of `w`. Then there is a characteristic pair `a < b < a + 1/2`
of angles of the two orbits whose parameter rays land together at a point `y`, the wake contains `c₀`, and for every `c ∈ M` in the wake the rays `a`, `b`
of `f_c` land together, on a repelling cycle in the end, with `c` inside. -/
theorem exists_wake_of_landing_pair {c₀ w : ℂ} (hc₀ : c₀ ∈ MandelbrotSet) {u u' : ℝ} (hp : 1 ≤ p) {m m' : ℤ}
    (hm : (2 : ℝ) ^ p * (2 ^ k * u) = 2 ^ k * u + m) (hm' : (2 : ℝ) ^ p * (2 ^ k * u') = 2 ^ k * u' + m') (hne : ∀ l : ℤ, u' ≠ u + l)
    (hu : Lands c₀ u w) (hu' : Lands c₀ u' w) (h0 : ∀ i, (fc c₀)^[i] w ≠ 0) (h1 : ∀ i, (fc c₀)^[i] w ≠ c₀)
    (hrep : 1 < ‖deriv ((fc c₀)^[p]) ((fc c₀)^[k] w)‖) :
    ∃ a b y, InOrb u u' a ∧ InOrb u u' b ∧ b < a + 1 / 2 ∧ PairAngles a b k p ∧ Tendsto (paraRay a) (𝓝[>] 1) (𝓝 y) ∧
      Tendsto (paraRay b) (𝓝[>] 1) (𝓝 y) ∧ c₀ ∈ wake a b y ∧
      ∀ c ∈ MandelbrotSet, c ∈ wake a b y → SideIn a b a b c ∧ SideData a b c ∧ TailLands c a b k p := by
  obtain ⟨a, b, v, S, hs, O⟩ := exists_charPair hc₀ hp hm hm' hne hu hu' h0 h1
  obtain ⟨i, rfl⟩ := S.mem
  have hper : ∀ {x : ℝ}, InOrb u u' x → ∃ n : ℤ, (2 : ℝ) ^ p * (2 ^ k * x) = 2 ^ k * x + n := by
    rintro x ⟨j, l, rfl | rfl⟩
    · exact ⟨2 ^ j * m + (2 ^ p - 1) * 2 ^ k * l, by push_cast; linear_combination (2 : ℝ) ^ j * hm⟩
    · exact ⟨2 ^ j * m' + (2 ^ p - 1) * 2 ^ k * l, by push_cast; linear_combination (2 : ℝ) ^ j * hm'⟩
  have hit : ∀ j, (fc c₀)^[j] ((fc c₀)^[i] w) = (fc c₀)^[j + i] w := fun j => (Function.iterate_add_apply _ _ _ _).symm
  have P : PairAngles a b k p := ⟨hp, S.lt, by linarith [S.len], hper S.orb₁, hper S.orb₂, O, fun φ h2 h3 j =>
    sameHalf_of_side hc₀ S.land₁ S.land₂ hs O (fun j => by rw [hit]; exact h0 _) h2 h3 j⟩
  have hfix : (fc c₀)^[p] ((fc c₀)^[k] w) = (fc c₀)^[k] w := iterate_fixed_of_landing hc₀ hm (hu.iterate hc₀ k)
  have hr : 1 < ‖deriv ((fc c₀)^[p]) ((fc c₀)^[k] ((fc c₀)^[i] w))‖ := by
    rw [hit, add_comm, Function.iterate_add_apply, deriv_iterate_cycle hp hfix (fun h => by rw [h, norm_zero] at hrep; linarith)]
    exact hrep
  have good : ∀ {x : ℝ}, Lands c₀ x ((fc c₀)^[i] w) → GoodRay c₀ x k p := fun hx =>
    ⟨_, _, hx.iterate hc₀ k, hr, hx, fun j _ => by rw [hit]; exact h1 _⟩
  obtain ⟨y, h₁, h₂⟩ := P.land_together
  refine ⟨a, b, y, S.orb₁, S.orb₂, S.len, P, h₁, h₂, P.mem_wake_of_sideIn h₁ h₂ hc₀ (good S.land₁) (good S.land₂) ?_, fun c hc hcW =>
    P.data_of_mem_wake h₁ h₂ hc hcW⟩
  exact sideIn_iff_ptSide.2 ⟨_, tendsto_extRay_of_dynRay S.land₁, tendsto_extRay_of_dynRay S.land₂, hs⟩

end

end MLC.Quadratic
