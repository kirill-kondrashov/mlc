import Mlc.Research.FixedCodes
import Mlc.Research.ReturnCode
import Mlc.Research.CycleRay
import Mlc.Research.Cusp

/-!
# Lemma T at every parameter with an indifferent cycle

**Rational rays separate the points of a cycle with the multiplier `1`** (`exists_classes_eq`), so Lemma T holds at every primitive root
(`nonempty_parameterRealization_of_primitive`). With the cusp, the satellite roots and the irrational case it holds at every parameter with an indifferent
cycle (**`nonempty_parameterRealization_of_indifferent_cycle`**).

Let `ζ` be the point of the cycle at the critical value, `n` its exact period. The pairs of rational rays that fall on repelling cycles separate `f^i(ζ)` from
`f^j(ζ)` if and only if `i ≢ j` modulo some `d ≤ n` (`exists_classes`). Suppose `d < n`. Then all fixed points of `f^d` are repelling.

* `false_of_rotation`: let `f^d(p) = p`, and let `2^d` fix none of the periodic rays at `p`. There is a ray `f₀` at `p` such that `ζ` is in the sector from
  each other ray to `f₀`. If `2^d` maps `e` to `f₀`, `f^d(ζ)` is in the sector from `f₀` to `2^d f₀`, and so is `ζ`, a contradiction. This needs that `f^d` maps
  the sectors that contain `ζ` to the sectors of the images (`ArcCode.sect`).
* The case `d = 1` (`false_of_one`): `p` is the fixed point of `f` that is not on the ray `0`.
* `false_of_equal`: if the ends of a characteristic pair `(a, b)` with the class of `ζ` on its side are fixed by `2^d`, a point `p` as above exists by a count
  of codes (`exists_fixed_of_code`): take the code of the second cut.
* `GoodPair.exists_fixed_pair`: otherwise the pull-backs of `(a, b)` converge to a pair `(θ, θ')` of fixed angles. `c` is in all the wakes, so it is the common
  root of the parameter rays `θ`, `θ'` or in their wake. The first is impossible, as there is no parabolic point of the period `d`. In the second case
  `(θ, θ')` is again such a pair, strictly inside. As there are finitely many fixed angles, this ends.

By hand: the local connectivity of `M` at these parameters is classical (Schleicher, <https://arxiv.org/abs/math/9902155>, uses Hubbard trees); this proof was
not taken from a source. No improvement on the literature.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c ζ p : ℂ} {n d : ℕ} {a b x y x' y' θ θ' t : ℝ} {v w w' : ℂ} {m m' : ℤ}

/-! ## The rotation at a fixed point -/

/-- The last ray before the point `q`. -/
lemma exists_last_ray (hc : c ∈ MandelbrotSet) (hp : RepPer c p) {q : ℂ} (hq : Reg c q) {O : Set ℝ} (hO : O.Finite)
    (hne : O.Nonempty) (hray : ∀ s ∈ O, PerRay c p s) (hlen : ∀ s ∈ O, ∀ t ∈ O, s < t + 1) :
    ∃ f ∈ O, ∀ e ∈ O, e ≠ f → CSide c e f p q := by
  obtain ⟨s₀, hs₀, hmin⟩ := hO.exists_minimal hne
  have hmin : ∀ s ∈ O, s₀ ≤ s := fun s hs => (le_total s₀ s).elim id fun h => hmin hs h
  have R : ∀ {e f}, e ∈ O → f ∈ O → e < f → RepPair c e f p := fun he hf h => hp.pair (hray _ he) (hray _ hf) h (hlen _ hf _ he)
  have opp : ∀ {e f}, e ∈ O → f ∈ O → e < f → PtSide (psiU c) f (e + 1) p q → CSide c f e p q := fun {e f} he hf h h1 =>
    ⟨1, by rw [Int.cast_one]; linarith [hlen _ hf _ he], by rw [Int.cast_one]; linarith, by rwa [Int.cast_one]⟩
  by_cases hex : {f ∈ O | s₀ < f ∧ PtSide (psiU c) s₀ f p q}.Nonempty
  · obtain ⟨f, ⟨hf, hsf, hfq⟩, hf'⟩ := (hO.subset (sep_subset _ _)).exists_minimal hex
    have hf' : ∀ e ∈ O, s₀ < e → PtSide (psiU c) s₀ e p q → f ≤ e := fun e he h1 h2 =>
      (le_total f e).elim id fun h => hf' ⟨he, h1, h2⟩ h
    refine ⟨f, hf, fun e he hef => ?_⟩
    rcases lt_or_gt_of_ne hef with h | h
    · refine ⟨0, by simpa using h, by simpa using hlen _ hf _ he, ?_⟩
      rw [Int.cast_zero, add_zero]
      rcases (hmin e he).eq_or_lt with rfl | h1
      · exact hfq
      · refine (side_split hc h1 h (R hs₀ hf hsf).len (hray _ hs₀).1 (hray _ he).1 (hray _ hf).1 (hq.1) hfq).resolve_left fun h2 => ?_
        exact absurd (hf' e he h1 h2) (not_le.2 h)
    · refine opp hf he h (((R hf he h).side_or hc hq).resolve_left fun h1 => ?_)
      exact (R hs₀ hf hsf).not_both hc hfq ((R hf he h).mono hc (R hs₀ hf hsf).opp le_rfl (hlen _ he _ hs₀).le h1)
  · refine ⟨s₀, hs₀, fun e he hes => ?_⟩
    have h := lt_of_le_of_ne (hmin e he) (Ne.symm hes)
    exact opp hs₀ he h (((R hs₀ he h).side_or hc hq).resolve_left fun h1 => hex ⟨e, he, h, h1⟩)

/-- **No rotation at a fixed point of `f^d`**, if `f^d` maps the sectors of `ζ` to the sectors of the images, and `ζ`, `f^d(ζ)` are not separated. -/
theorem false_of_rotation (hc : c ∈ MandelbrotSet) (P : RegPt c ζ) (hp : RepPer c p) (ht : PerRay c p t) (hfix : (fc c)^[d] p = p)
    (hrot : ∀ (i : ℕ) (l : ℤ), (2 : ℝ) ^ d * (2 ^ (d * i) * t) ≠ 2 ^ (d * i) * t + l)
    (hsame : ∀ a b v, RepPair c a b v → PtSide (psiU c) a b v ((fc c)^[d] ζ) → PtSide (psiU c) a b v ζ)
    (hsect : ∀ i j : ℕ, (∀ l : ℤ, (2 : ℝ) ^ (d * j) * t ≠ 2 ^ (d * i) * t + l) → CSide c (2 ^ (d * i) * t) (2 ^ (d * j) * t) p ζ →
      CSide c (2 ^ d * (2 ^ (d * i) * t)) (2 ^ d * (2 ^ (d * j) * t)) p ((fc c)^[d] ζ)) : False := by
  obtain ⟨hl, Q, hQ, j₀, hj₀⟩ := id ht
  have hray : ∀ i, PerRay c p (2 ^ (d * i) * t) := fun i => by
    refine ⟨?_, Q, hQ, 2 ^ (d * i) * j₀, by push_cast; linear_combination (2 : ℝ) ^ (d * i) * hj₀⟩
    have := hl.iterate hc (d * i)
    rwa [Function.iterate_mul, Function.iterate_fixed hfix] at this
  set O : Set ℝ := {s | ∃ i : ℕ, s = Int.fract (2 ^ (d * i) * t)} with hO
  have hfr : ∀ s : ℝ, ∃ k : ℤ, Int.fract s = s + k := fun s => ⟨-⌊s⌋, by rw [Int.fract]; push_cast; ring⟩
  have hfr' : ∀ s : ℝ, ∃ k : ℤ, s = Int.fract s + k := fun s => ⟨⌊s⌋, (Int.fract_add_floor s).symm⟩
  have hOf : O.Finite := (finite_fract_orbit (u := t) (k := 0) hQ (m := j₀) (by simpa using hj₀)).subset fun s ⟨i, hi⟩ => ⟨d * i, hi⟩
  have hOr : ∀ s ∈ O, PerRay c p s := by
    rintro s ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := hfr (2 ^ (d * i) * t)
    rw [hk]; exact (hray i).add_int k
  obtain ⟨f, ⟨i, hi⟩, hlast⟩ := exists_last_ray hc hp (P.reg 0) hOf ⟨_, 0, rfl⟩ hOr (by
    rintro s ⟨i, rfl⟩ s' ⟨j, rfl⟩
    linarith [Int.fract_lt_one ((2 : ℝ) ^ (d * i) * t), Int.fract_nonneg ((2 : ℝ) ^ (d * j) * t)])
  rw [Function.iterate_zero, id] at hlast
  have hcong : ∀ {i j : ℕ}, Int.fract ((2 : ℝ) ^ (d * j) * t) = Int.fract (2 ^ (d * i) * t) ↔ ∃ l : ℤ, (2 : ℝ) ^ (d * j) * t = 2 ^ (d * i) * t + l :=
    fun {i j} => by
      rw [Int.fract_eq_fract]
      exact ⟨fun ⟨l, hl⟩ => ⟨l, by linarith⟩, fun ⟨l, hl⟩ => ⟨l, by linarith⟩⟩
  have hsucc : ∀ i : ℕ, (2 : ℝ) ^ (d * (i + 1)) * t = 2 ^ d * (2 ^ (d * i) * t) := fun i => by rw [mul_add, mul_one, pow_add]; ring
  -- the sector statement for two rays of the orbit
  have hS : ∀ j, (∀ l : ℤ, (2 : ℝ) ^ (d * j) * t ≠ 2 ^ (d * i) * t + l) → CSide c (2 ^ (d * j) * t) (2 ^ (d * i) * t) p ζ := by
    intro j hj
    have := hlast _ ⟨j, rfl⟩ fun e => by
      rw [hi] at e
      obtain ⟨l, hl⟩ := hcong.1 e
      exact hj l hl
    rw [hi] at this
    exact this.shift (hfr' _) (hfr' _)
  -- a preimage of the last ray in the orbit
  obtain ⟨j, l, hj⟩ : ∃ (j : ℕ) (l : ℤ), (2 : ℝ) ^ (d * (j + 1)) * t = 2 ^ (d * i) * t + l := by
    obtain ⟨l, hl⟩ := exists_period_mul (θ := t) ⟨j₀, hj₀⟩ d
    refine ⟨i + (Q - 1), 2 ^ (d * i) * l, ?_⟩
    have e : d * (i + (Q - 1) + 1) = d * i + Q * d := by
      rw [show i + (Q - 1) + 1 = i + Q by omega]; ring
    rw [e, pow_add]; push_cast; linear_combination (2 : ℝ) ^ (d * i) * hl
  have h1 : ∀ l : ℤ, (2 : ℝ) ^ (d * j) * t ≠ 2 ^ (d * i) * t + l := by
    intro l' hl'
    refine hrot i (l - 2 ^ d * l') ?_
    rw [hsucc, hl'] at hj
    push_cast; linear_combination hj
  have h2 := hsect j i (fun l hl => h1 (-l) (by push_cast; linarith)) (hS j h1)
  -- the point `ζ` is in the sector of the images
  have h3 : CSide c (2 ^ (d * i) * t) (2 ^ (d * (i + 1)) * t) p ζ := by
    have h4 := h2.shift (e' := 2 ^ (d * i) * t) (f' := 2 ^ (d * (i + 1)) * t) ⟨-l, by rw [← hsucc, hj]; push_cast; ring⟩ ⟨0, by rw [hsucc]; simp⟩
    obtain ⟨k, k1, k2, h5⟩ := h4
    exact ⟨k, k1, k2, hsame _ _ _ (hp.pair (hray i) ((hray (i + 1)).add_int k) k1 k2) h5⟩
  exact h3.not_symm hc hp (hray i) (hray (i + 1)) (hS (i + 1) fun l hl => hrot i l (by rw [← hsucc]; exact hl))

/-! ## The classes of the cycle -/

/-- No repelling pair separates `f^i(ζ)` from `f^j(ζ)`. -/
def Insep (c ζ : ℂ) (i j : ℕ) : Prop := ∀ a b v, RepPair c a b v → (PtSide (psiU c) a b v ((fc c)^[i] ζ) ↔ PtSide (psiU c) a b v ((fc c)^[j] ζ))

lemma Insep.succ (hc : c ∈ MandelbrotSet) (P : RegPt c ζ) {i j : ℕ} (h : Insep c ζ i j) : Insep c ζ (i + 1) (j + 1) := by
  have key : ∀ {a b v}, RepPair c a b v → ¬ PtSide (psiU c) a b v c →
      (PtSide (psiU c) a b v ((fc c)^[i + 1] ζ) ↔ PtSide (psiU c) a b v ((fc c)^[j + 1] ζ)) := by
    intro a b v R hcs
    obtain ⟨w, L, hw⟩ := R.lift hc P hcs
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', RepPair.side_half_iff hc L hw R.len, RepPair.side_half_iff hc L hw R.len,
      h _ _ _ L, h _ _ _ (L.neg hc)]
  intro a b v R
  by_cases hcs : PtSide (psiU c) a b v c
  · have h1 := key R.opp (R.not_both hc hcs)
    have h2 : ∀ k, PtSide (psiU c) a b v ((fc c)^[k] ζ) ↔ ¬ PtSide (psiU c) b (a + 1) v ((fc c)^[k] ζ) := fun k =>
      ⟨fun h => R.not_both hc h, fun h => (R.side_or hc (P.reg k)).resolve_right h⟩
    rw [h2, h2, h1]
  · exact key R hcs

lemma Insep.trans {i j k : ℕ} (h : Insep c ζ i j) (h' : Insep c ζ j k) : Insep c ζ i k := fun a b v R => (h a b v R).trans (h' a b v R)

lemma Insep.symm {i j : ℕ} (h : Insep c ζ i j) : Insep c ζ j i := fun a b v R => (h a b v R).symm

/-- A pair that separates two points that are not in one class, in a given order. -/
lemma exists_pair_of_not_insep (hc : c ∈ MandelbrotSet) (P : RegPt c ζ) {i j : ℕ} (h : ¬ Insep c ζ i j) :
    ∃ a b v, RepPair c a b v ∧ PtSide (psiU c) a b v ((fc c)^[i] ζ) ∧ ¬ PtSide (psiU c) a b v ((fc c)^[j] ζ) := by
  simp only [Insep, not_forall] at h
  obtain ⟨a, b, v, R, h3⟩ := h
  by_cases h4 : PtSide (psiU c) a b v ((fc c)^[i] ζ)
  · exact ⟨a, b, v, R, h4, fun h5 => h3 ⟨fun _ => h5, fun _ => h4⟩⟩
  · have h5 : PtSide (psiU c) a b v ((fc c)^[j] ζ) := by
      by_contra h5; exact h3 ⟨fun h => (h4 h).elim, fun h => (h5 h).elim⟩
    exact ⟨b, a + 1, v, R.opp, (R.side_or hc (P.reg i)).resolve_left h4, R.not_both hc h5⟩

/-- **The classes are the classes modulo some `d ≤ n`.** -/
theorem exists_classes (hc : c ∈ MandelbrotSet) (P : ParaPt c ζ n)
    (hval : ∀ a b v, RepPair c a b v → (PtSide (psiU c) a b v c ↔ PtSide (psiU c) a b v ζ)) :
    ∃ d, 1 ≤ d ∧ d ≤ n ∧ (∀ i j, i ≡ j [MOD d] → Insep c ζ i j) ∧ (2 ≤ d → CycleClasses c ζ d) := by
  classical
  have hn := P.pos
  have hsh : ∀ {i j}, Insep c ζ i j → ∀ k, Insep c ζ (i + k) (j + k) := fun h k => by
    induction k with
    | zero => exact h
    | succ k ih => exact ih.succ hc P.regPt
  have hperiod : ∀ i k, (fc c)^[i + n * k] ζ = (fc c)^[i] ζ := fun i k => by
    rw [Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed P.fix]
  have hex : ∃ d, 1 ≤ d ∧ Insep c ζ 0 d := ⟨n, hn, fun a b v _ => by
    have := hperiod 0 1; rw [zero_add, mul_one] at this; rw [this]⟩
  obtain ⟨hd, h0⟩ := Nat.find_spec hex
  set d := Nat.find hex with hdef
  have hmin : ∀ k, 1 ≤ k → k < d → ¬ Insep c ζ 0 k := fun k h1 h2 h => Nat.find_min hex h2 ⟨h1, h⟩
  have hstep : ∀ i k, Insep c ζ i (i + d * k) := fun i k => by
    induction k with
    | zero => exact fun _ _ _ _ => Iff.rfl
    | succ k ih =>
      refine ih.trans ?_
      have := hsh h0 (i + d * k)
      rwa [zero_add, show d + (i + d * k) = i + d * (k + 1) by ring] at this
  have hred : ∀ i, Insep c ζ (i % d) i := fun i => by
    have := hstep (i % d) (i / d); rwa [Nat.mod_add_div] at this
  have hsep : ∀ i j, i % d < j % d → ¬ Insep c ζ i j := fun i j hij h => by
    have h1 := hsh (((hred i).trans h).trans (hred j).symm) (n * (i % d) - i % d)
    have h2 : i % d ≤ n * (i % d) := Nat.le_mul_of_pos_left _ hn
    refine hmin (j % d - i % d) (by omega) (by have := Nat.mod_lt j hd; omega) fun a b v R => ?_
    have h3 := h1 a b v R
    rw [show i % d + (n * (i % d) - i % d) = 0 + n * (i % d) by omega,
      show j % d + (n * (i % d) - i % d) = (j % d - i % d) + n * (i % d) by omega, hperiod, hperiod] at h3
    exact h3
  have hsame : ∀ i j, i ≡ j [MOD d] → Insep c ζ i j := fun i j hij => by
    have h1 := hred i
    rw [show i % d = j % d from hij] at h1
    exact h1.symm.trans (hred j)
  refine ⟨d, hd, Nat.find_min' hex ⟨hn, fun a b v _ => by have := hperiod 0 1; rw [zero_add, mul_one] at this; rw [this]⟩, hsame, fun h2 =>
    ⟨P.regPt, hval, h2, fun i j hij => ?_, fun i j hij a b v R h => (hsame i j hij a b v R).1 h⟩⟩
  have h3 : ¬ Insep c ζ i j := by
    rcases lt_or_gt_of_ne (show i % d ≠ j % d from hij) with h | h
    · exact hsep i j h
    · exact fun h' => hsep j i h h'.symm
  exact exists_pair_of_not_insep hc P.regPt h3

/-! ## One class -/

/-- **There is more than one class**, if the fixed points of `f` are repelling. -/
theorem false_of_one_class (hc : c ∈ MandelbrotSet) (P : RegPt c ζ) (hrep : ∀ p, (fc c)^[1] p = p → 1 < ‖deriv ((fc c)^[1]) p‖)
    (hval : ∀ a b v, RepPair c a b v → (PtSide (psiU c) a b v c ↔ PtSide (psiU c) a b v ζ)) (h : Insep c ζ 0 1) : False := by
  obtain ⟨S, hS, hmem⟩ := card_fixed (c := c) le_rfl fun p hp e => by have := hrep p hp; rw [e, norm_one] at this; exact lt_irrefl _ this
  obtain ⟨p₁, p₂, h12, e⟩ := Finset.card_eq_two.1 (by simpa using hS)
  -- the point that is not on the ray `0`
  obtain ⟨p, hp, h0⟩ : ∃ p, (fc c)^[1] p = p ∧ ¬ Lands c 0 p := by
    have e1 := (hmem p₁).1 (by simp [e])
    have e2 := (hmem p₂).1 (by simp [e])
    by_cases h : Lands c 0 p₁
    · exact ⟨p₂, e2, fun h' => h12 (tendsto_nhds_unique h h')⟩
    · exact ⟨p₁, e1, h⟩
  obtain ⟨t, Q, hQ, hj, hl⟩ := exists_ray_lands_of_repelling hc hp (hrep p hp)
  have hper : RepPer c p := ⟨1, le_rfl, hp, hrep p hp⟩
  have ht : PerRay c p t := ⟨hl, Q, hQ, hj⟩
  have hray : ∀ i : ℕ, PerRay c p (2 ^ i * t) := fun i => by
    obtain ⟨j, hj⟩ := hj
    refine ⟨?_, Q, hQ, 2 ^ i * j, by push_cast; linear_combination (2 : ℝ) ^ i * hj⟩
    have := hl.iterate hc i
    rwa [show (fc c)^[i] p = p by have := Function.iterate_fixed hp i; rwa [Function.iterate_one] at this] at this
  refine false_of_rotation (d := 1) hc P hper ht hp (fun i l hl' => h0 ?_) (fun a b v R h' => (h a b v R).2 h') fun i j _ H => ?_
  · have h1 : (2 : ℝ) ^ (1 * i) * t = l := by linear_combination hl'
    have h2 := (hray (1 * i)).1
    rw [h1] at h2
    simpa using h2.add_int (-l)
  · have h1 := cside_critical hc P hper (hray _) (hray _) (P.reg 0) (fun a b v R h' => (hval a b v R).2 ((h a b v R).2 h')) H
    rw [Function.iterate_one] at hp
    rw [Function.iterate_zero, id, hp] at h1
    simpa only [pow_one, Function.iterate_one] using h1

/-- **There is more than one class**, if the period is at least `2`. -/
theorem false_of_one (hc : c ∈ MandelbrotSet) (P : ParaPt c ζ n) (hn : 2 ≤ n) (hmin : Function.minimalPeriod (fc c) ζ = n)
    (hval : ∀ a b v, RepPair c a b v → (PtSide (psiU c) a b v c ↔ PtSide (psiU c) a b v ζ)) (h : Insep c ζ 0 1) : False := by
  refine false_of_one_class hc P.regPt (fun p hp => P.repelling le_rfl hp fun i hi => by
    have h1 : (fc c)^[1] ((fc c)^[i] ζ) = (fc c)^[i] ζ := by rw [hi, hp]
    rw [← Function.iterate_add_apply] at h1
    have h2 := (iterate_eq_iff_modEq (by omega) hmin (1 + i) i).1 h1
    have h3 : 1 ≡ 0 [MOD n] := Nat.ModEq.add_right_cancel' i (by simpa using h2)
    rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h3; omega) hval h

/-! ## Characteristic pairs with fixed angles -/

/-- A characteristic pair with the class of `ζ` alone on its side. -/
def GoodPair (c ζ : ℂ) (d : ℕ) (a b : ℝ) : Prop := ∃ v, RepPair c a b v ∧ Single c ζ d 0 a b v ∧ OffSector a b

/-- An angle in `(a, b)` modulo `1` that is fixed by `2^d` and in an arc is the fixed angle of this arc. -/
lemma eq_of_fixed_in_arc {M l : ℤ} {s ϑ r r' : ℝ} (hd : 1 ≤ d) (hba : b < a + 1) (h1 : (2 : ℝ) ^ d * r = a + M) (h2 : (2 : ℝ) ^ d * r' = b + M)
    (h3 : (2 : ℝ) ^ d * ϑ = ϑ + M) (hs : (2 : ℝ) ^ d * s = s + l) (h4 : r < s) (h5 : s < r') (h6 : a ≤ s) (h7 : s ≤ b) : s = ϑ := by
  have h0 : (0 : ℝ) < 2 ^ d := by positivity
  have h21 : (1 : ℝ) < 2 ^ d := one_lt_pow₀ (by norm_num) (by omega)
  have h8 := mul_lt_mul_of_pos_left h4 h0
  have h9 := mul_lt_mul_of_pos_left h5 h0
  have e : l = M := by
    have e1 : (l : ℝ) < ((M + 1 : ℤ) : ℝ) := by push_cast; linarith
    have e2 : ((M - 1 : ℤ) : ℝ) < (l : ℝ) := by push_cast; linarith
    have e1 := Int.cast_lt.1 e1
    have e2 := Int.cast_lt.1 e2
    omega
  rw [e] at hs
  have h10 : ((2 : ℝ) ^ d - 1) * (s - ϑ) = 0 := by linear_combination hs - h3
  rcases mul_eq_zero.1 h10 with h | h <;> linarith

section Fixed

variable (C : CycleClasses c ζ d) (hc : c ∈ MandelbrotSet) (hcl : c ∈ closure (MandelbrotSet : Set ℂ)ᶜ)
  (hrep : ∀ p, (fc c)^[d] p = p → 1 < ‖deriv ((fc c)^[d]) p‖)
include C hc hrep

include hcl in
/-- **The ends of a characteristic pair are not fixed by its return.** -/
theorem false_of_equal (R : RepPair c a b v) (hS : Single c ζ d 0 a b v) (T : Return c ζ d a b a y x' b w w' m m') (A : ArcCode c ζ d a b d a y x' b) :
    False := by
  have P := C.reg
  have hd := C.two
  have hba := R.len
  have g1 := T.h₂
  have g2 := T.cut.lt
  have g3 := T.h₃
  -- the parameters off `M` near `c`
  obtain ⟨k, q, m₁, m₂, hq, hm₁, hm₂, hr⟩ := R.rep
  have hd0 : deriv ((fc c)^[k]) v ≠ 0 := fun h => by
    obtain ⟨i, -, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 h
    exact R.iterate_ne_zero hc P i h0
  have hD : SideData a b c := ⟨_, v, k, q, m₁, m₂, hq, hm₁, hm₂, R.left.iterate hc k, R.right.iterate hc k, hr, R.left, R.right, hd0,
    fun e => R.iterate_ne_value hc P 0 e.symm⟩
  obtain ⟨φ₁, s₀, hs₀, hφ₁, hφ₂, hJ⟩ := (C.val _ _ _ R).2 hS.1
  have hU := iterate_side_eventually hc R.lt hba hD R.left 0 hs₀ hJ
  obtain ⟨φ₀, r, hr1, hφ₀, hUφ, hcode⟩ := exists_fixed_of_code hc hcl (by omega) hrep hU
  obtain ⟨l, l1, l2⟩ := hUφ.2 (paraRay_mem hr1) hφ₁ hφ₂ φ₀ r hr1 rfl
  rw [pow_zero, one_mul] at l1 l2
  set φ := φ₀ + l with hφ
  have hirr : Irrational φ := hφ₀.add_intCast l
  obtain ⟨p, t, Q, hp, hl, hQ, ht, hbit⟩ := hcode l fun j => if j + 1 < d then Bit φ (2 ^ j * a) else Bit φ (2 ^ (d - 1) * x')
  have ha : ∃ j : ℤ, (2 : ℝ) ^ d * a = a + j := ⟨m, T.ex⟩
  have hgx : Gen φ (2 ^ (d - 1) * x') := fun j hj => by
    have h1 : (1 : ℝ) < 2 ^ d := one_lt_pow₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ d - 1 ≠ 0 := by linarith
    have h3 : a = m / (2 ^ d - 1) := by rw [eq_div_iff h2]; linear_combination T.ex
    refine hirr ⟨m / (2 ^ d - 1) + m' + j, ?_⟩
    push_cast
    rw [← h3, ← T.ex', ← hj, ← two_mul_pow_pred (show 1 ≤ d by omega)]; ring
  -- the code of the images of `t`
  have hgt : ∀ i, Gen φ (2 ^ i * t) := Gen.of_irrational hirr hQ ht
  have e2 : ∀ i k : ℕ, (2 : ℝ) ^ k * (2 ^ (d * i) * t) = 2 ^ (d * i + k) * t := fun i k => by rw [pow_add]; ring
  have hs1 : ∀ i k, k + 1 < d → SameHalf φ (2 ^ k * (2 ^ (d * i) * t)) (2 ^ k * a) := fun i k hk => by
    rw [e2, sameHalf_iff (hgt _) (Gen.of_irrational hirr (by omega) ha k), hbit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), ite_eq_left hk]
  have hs2 : ∀ i, SameHalf φ (2 ^ (d - 1) * (2 ^ (d * i) * t)) (2 ^ (d - 1) * x') := fun i => by
    rw [e2, sameHalf_iff (hgt _) hgx, hbit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]
  have hsucc : ∀ i : ℕ, (2 : ℝ) ^ (d * (i + 1)) * t = 2 ^ d * (2 ^ (d * i) * t) := fun i => by rw [mul_add, mul_one, pow_add]; ring
  -- all images are in `(a, b)`
  have hin : ∀ i, ∃ k : ℤ, a < 2 ^ (d * i) * t + k ∧ 2 ^ (d * i) * t + k < b := by
    intro i
    set s := (2 : ℝ) ^ (d * i) * t with hs
    obtain ⟨k, k1, k2⟩ : ∃ k : ℤ, a < 2 ^ d * s + k ∧ 2 ^ d * s + k ≤ a + 1 := by
      refine ⟨⌊a - 2 ^ d * s⌋ + 1, ?_, ?_⟩ <;> push_cast <;>
        linarith [Int.lt_floor_add_one (a - 2 ^ d * s), Int.floor_le (a - 2 ^ d * s)]
    rcases lt_or_ge (2 ^ d * s + k) b with h | h
    · obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := A.inn φ l1 l2 s ⟨k, k1, h⟩ (hs1 i)
      · exact ⟨j, h1, by linarith⟩
      · exact ⟨j, by linarith, h2⟩
    · obtain ⟨j, h1, h2⟩ := (A.cut φ l1 l2 s ⟨k, h, k2⟩ (hs1 i)).2 (hs2 i)
      exact ⟨j, by linarith, by linarith⟩
  have harc : ∀ i, InArcs a y x' b (2 ^ (d * i) * t) := fun i => by
    obtain ⟨k, hk⟩ := hin (i + 1)
    rw [hsucc] at hk
    exact A.inn φ l1 l2 _ ⟨k, hk⟩ (hs1 i)
  have hper : RepPer c p := ⟨d, by omega, hp, hrep p hp⟩
  have hray : ∀ i, PerRay c p (2 ^ (d * i) * t) := fun i => by
    obtain ⟨j, hj⟩ := ht
    refine ⟨?_, Q, hQ, 2 ^ (d * i) * j, by push_cast; linear_combination (2 : ℝ) ^ (d * i) * hj⟩
    have := hl.iterate hc (d * i)
    rwa [Function.iterate_mul, Function.iterate_fixed hp] at this
  obtain ⟨jb, hjb⟩ : ∃ j : ℤ, (2 : ℝ) ^ d * b = b + j := ⟨m', T.ey'⟩
  refine false_of_rotation hc P hper ⟨hl, Q, hQ, ht⟩ hp (fun i l hl' => ?_) (fun a b v R h => C.same d 0 (by rw [Nat.ModEq, Nat.mod_self, Nat.zero_mod]) _ _ _ R h)
    fun i j hij H => ?_
  · obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := harc i
    · have := eq_of_fixed_in_arc (M := m) (l := l + (2 ^ d - 1) * k) (show 1 ≤ d by omega) hba T.ex T.ey T.ex (s := 2 ^ (d * i) * t + k)
        (by push_cast; linear_combination hl') h1 h2 h1.le (by linarith)
      linarith
    · have := eq_of_fixed_in_arc (M := m') (l := l + (2 ^ d - 1) * k) (show 1 ≤ d by omega) hba T.ex' T.ey' T.ey' (s := 2 ^ (d * i) * t + k)
        (by push_cast; linear_combination hl') h1 h2 (by linarith) h2.le
      linarith
  · have := A.sect p _ _ hper (hray i) (hray j) (harc i) (harc j) hij (by rw [Nat.sub_self]; exact H)
    rwa [hp] at this

omit hrep in
/-- The return of a good pair is the pair itself, or strictly inside with its limit angles. -/
lemma equal_or_strict (R : RepPair c a b v) (T : Return c ζ d a b x y x' y' w w' m m') (L : Limits d x y x' y' θ θ' m m') :
    (x = a ∧ y' = b) ∨ (a < θ ∧ θ' < b) := by
  have P := C.reg
  have hn : 1 ≤ d := by have := C.two; omega
  have g1 := T.h₁
  have g2 := T.h₂
  have g4 := T.h₄
  have g5 := T.outer.lt
  have hba := R.len
  by_cases h1 : a < θ
  · by_cases h2 : θ' < b
    · exact Or.inr ⟨h1, h2⟩
    have e : θ' = b := le_antisymm (L.h₄.trans g4) (not_lt.1 h2)
    have e1 : y' = b := le_antisymm g4 (e ▸ L.h₄)
    refine Or.inl ⟨?_, e1⟩
    have hw := T.outer
    rw [e1] at hw
    obtain rfl := tendsto_nhds_unique hw.right R.right
    have hfix : ∃ j : ℤ, (2 : ℝ) ^ d * b = b + j := ⟨m', by rw [← e]; exact L.per'⟩
    obtain ⟨j, hj⟩ := fixed_of_lands_together hc P hn hw (Or.inl rfl) hw.right hfix
    by_contra hne
    exact not_int_between (lt_of_le_of_ne g1 (Ne.symm hne)) (by linarith [T.outer.lt]) (m - j) (by push_cast; linarith [T.ex])
  · have e : θ = a := le_antisymm (not_lt.1 h1) (g1.trans L.h₁)
    have e1 : x = a := le_antisymm (e ▸ L.h₁) g1
    refine Or.inl ⟨e1, ?_⟩
    have hw := T.outer
    rw [e1] at hw
    obtain rfl := tendsto_nhds_unique hw.left R.left
    have hfix : ∃ j : ℤ, (2 : ℝ) ^ d * a = a + j := ⟨m, by rw [← e]; exact L.per⟩
    obtain ⟨j, hj⟩ := fixed_of_lands_together hc P hn hw (Or.inr rfl) hw.left hfix
    by_contra hne
    exact not_int_between (lt_of_le_of_ne g4 hne) (by linarith) (j - m') (by push_cast; linarith [T.ey'])

include hcl in
/-- **The next pair**, strictly inside in the limit. -/
lemma GoodPair.next (G : GoodPair c ζ d a b) : ∃ x y x' y' w w' m m' θ θ', Return c ζ d a b x y x' y' w w' m m' ∧ Limits d x y x' y' θ θ' m m' ∧
    a < θ ∧ θ' < b ∧ GoodPair c ζ d x y' := by
  obtain ⟨v, R, hS, O⟩ := G
  have hn : 1 ≤ d := by have := C.two; omega
  obtain ⟨x, y, x', y', w, w', m, m', T, A⟩ := exists_return_code C hc R hS O
  obtain ⟨θ, θ', L⟩ := T.exists_limits hn
  rcases equal_or_strict C hc R T L with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
  · exact (false_of_equal C hc hcl hrep R hS T A).elim
  · exact ⟨x, y, x', y', w, w', m, m', θ, θ', T, L, h1, h2, w', T.outer, ⟨T.mem, fun j hj => hS.2 j (T.outer.mono hc R T.h₁ T.h₄ hj)⟩, T.offSector R O⟩

include hcl in
/-- **A good pair of fixed angles strictly inside a good pair.** -/
theorem GoodPair.exists_fixed_pair (G : GoodPair c ζ d a b) : ∃ θ θ', a < θ ∧ θ' < b ∧ GoodPair c ζ d θ θ' ∧ (∃ j : ℤ, (2 : ℝ) ^ d * θ = θ + j) ∧
    ∃ j : ℤ, (2 : ℝ) ^ d * θ' = θ' + j := by
  have P := C.reg
  have hn : 1 ≤ d := by have := C.two; omega
  have h20 : (0 : ℝ) < 2 ^ d := by positivity
  -- the sequence of the returns
  let S := {g : ℝ × ℝ // GoodPair c ζ d g.1 g.2}
  have hnext : ∀ g : S, ∃ g' : S, ∃ y x' w w' m m' θ θ', Return c ζ d g.1.1 g.1.2 g'.1.1 y x' g'.1.2 w w' m m' ∧
      Limits d g'.1.1 y x' g'.1.2 θ θ' m m' ∧ g.1.1 < θ ∧ θ' < g.1.2 := fun g => by
    obtain ⟨x, y, x', y', w, w', m, m', θ, θ', T, L, h1, h2, G'⟩ := g.2.next C hc hcl hrep
    exact ⟨⟨(x, y'), G'⟩, y, x', w, w', m, m', θ, θ', T, L, h1, h2⟩
  choose nxt hnxt using hnext
  let sq : ℕ → S := fun k => nxt^[k] ⟨(a, b), G⟩
  have hsq : ∀ k, sq (k + 1) = nxt (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  have hT := fun k => hnxt (sq k)
  simp only [← hsq] at hT
  choose Y X' w w' M M' Θ Θ' T L h1 h2 using hT
  set A : ℕ → ℝ := fun k => (sq k).1.1 with hA
  set B : ℕ → ℝ := fun k => (sq k).1.2 with hB
  have hAm : Monotone A := monotone_nat_of_le_succ fun k => (T k).h₁
  have hBm : Antitone B := antitone_nat_of_succ_le fun k => (T k).h₄
  have hAB : ∀ k, A k < B k := fun k => by obtain ⟨v, R, -⟩ := (sq k).2; exact R.lt
  -- the integers are constant in the end
  have hconst : ∀ {u : ℕ → ℝ} {z : ℕ → ℤ} {l : ℝ}, Tendsto u atTop (𝓝 l) → (∀ k, (2 : ℝ) ^ d * u (k + 1) = u k + z k) →
      ∃ (z₀ : ℤ), ∀ᶠ k in atTop, z k = z₀ := by
    intro u z l hu hz
    have h3 : Tendsto (fun k => (z k : ℝ)) atTop (𝓝 (2 ^ d * l - l)) :=
      (((hu.comp (tendsto_add_atTop_nat 1)).const_mul _).sub hu).congr fun k => by simp only [Function.comp_apply]; linarith [hz k]
    have h4 := (Metric.tendsto_nhds.1 h3) (1 / 2) (by norm_num)
    obtain ⟨K, hK⟩ := eventually_atTop.1 h4
    refine ⟨z K, eventually_atTop.2 ⟨K, fun k hk => ?_⟩⟩
    have h5 := dist_triangle_right (z k : ℝ) (z K) (2 ^ d * l - l)
    have h6 : dist (z k : ℝ) (z K) < 1 := by linarith [hK k hk, hK K le_rfl]
    rw [Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at h6
    have h7 : |z k - z K| < 1 := by exact_mod_cast h6
    have := abs_lt.1 h7
    omega
  have hAl := tendsto_atTop_ciSup hAm ⟨B 0, by rintro _ ⟨k, rfl⟩; exact (hAB k).le.trans (hBm (Nat.zero_le k))⟩
  have hBl := tendsto_atTop_ciInf hBm ⟨A 0, by rintro _ ⟨k, rfl⟩; exact (hAm (Nat.zero_le k)).trans (hAB k).le⟩
  obtain ⟨m, hm⟩ := hconst hAl fun k => (T k).ex
  obtain ⟨m', hm'⟩ := hconst hBl fun k => (T k).ey'
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hm.and hm')
  obtain ⟨v, R, hS, O⟩ := (sq K).2
  have TK := T K
  have LK := L K
  rw [(hK K le_rfl).1, (hK K le_rfl).2] at TK LK
  set θ := Θ K with hθ
  set θ' := Θ' K with hθ'
  obtain ⟨r, q, BB, -⟩ := R.pairAngles hc P O ((C.val _ _ _ R).2 hS.1)
  have D := TK.oddPull hn hc P R O ((C.val _ _ _ TK.outer).2 TK.mem) LK (h1 K) (h2 K) BB
  -- the pull-backs are the sequence
  have eA : ∀ k, backSeq d θ (A K) k = A (K + k) := fun k => by
    induction k with
    | zero => rw [backSeq_zero]; rfl
    | succ k ih =>
      refine mul_left_cancel₀ h20.ne' ?_
      rw [backSeq_succ LK.per, ih, show K + (k + 1) = K + k + 1 by ring]
      have := (T (K + k)).ex
      rw [(hK (K + k) (by omega)).1] at this; exact this.symm
  have eB : ∀ k, backSeq d θ' (B K) k = B (K + k) := fun k => by
    induction k with
    | zero => rw [backSeq_zero]; rfl
    | succ k ih =>
      refine mul_left_cancel₀ h20.ne' ?_
      rw [backSeq_succ LK.per', ih, show K + (k + 1) = K + k + 1 by ring]
      have := (T (K + k)).ey'
      rw [(hK (K + k) (by omega)).2] at this; exact this.symm
  obtain ⟨X, c₁, hx, hlim, -⟩ := D.exists_roots
  have hcW : ∀ k, c ∈ wake (backSeq d θ (A K) k) (backSeq d θ' (B K) k) (X k) := fun k => by
    have h3 := hx k
    rw [eA, eB] at h3 ⊢
    obtain ⟨v, R, hS, O⟩ := (sq (K + k)).2
    obtain ⟨-, -, -, hw⟩ := R.pairAngles hc P O ((C.val _ _ _ R).2 hS.1)
    exact hw _ h3.1 h3.2
  have hlt := D.lim.lt
  have hlen := D.lim.len
  have hba := R.len
  have horb : ∀ (j : ℕ) (l : ℤ), θ' ≠ 2 ^ j * θ + l := by
    intro j l h
    obtain ⟨i, hi⟩ := exists_pow_mod LK.per j
    rcases Nat.eq_zero_or_pos (j % d) with h0 | h0
    · rw [h0, pow_zero, one_mul] at hi
      exact not_int_between hlt hlen (i + l) (by rw [h, hi]; push_cast; ring)
    · refine TK.gap (j % d) h0 (Nat.mod_lt _ hn) θ (Or.inl ⟨LK.h₁, LK.h₂.le⟩) (i + l) ?_
      have e : 2 ^ (j % d) * θ + ((i + l : ℤ) : ℝ) = θ' := by rw [h, hi]; push_cast; ring
      rw [e]; exact ⟨(h1 K).trans hlt, h2 K⟩
  have Xr : OddRoots (backSeq d θ (A K)) (backSeq d θ' (B K)) θ θ' X c₁ := ⟨fun k => (hx k).1, fun k => (hx k).2, hlim.1, hlim.2⟩
  have hW : c ∈ wake θ θ' c₁ := by
    refine (D.eq_root_or_mem_wake Xr horb hc hcW).resolve_left fun e => ?_
    obtain ⟨z, -, hz, hz1⟩ := rayAccum_periodic_parabolic hn LK.per (mem_rayAccum_of_tendsto (e ▸ hlim.1))
    have := hrep z hz
    rw [hz1, norm_one] at this; exact lt_irrefl _ this
  obtain ⟨u, u1, u2, u3⟩ := sideIn_iff_ptSide.1 (D.lim.data_of_mem_wake hlim.1 hlim.2 hc hW).1
  have u1 := tendsto_dynRay_of_extRay u1
  have u2 := tendsto_dynRay_of_extRay u2
  have huf : (fc c)^[d] u = u := iterate_fixed_of_landing hc LK.per u1
  have R' : RepPair c θ θ' u := RepPer.pair ⟨d, hn, huf, hrep u huf⟩ ⟨u1, d, hn, m, LK.per⟩ ⟨u2, d, hn, m', LK.per'⟩ hlt hlen
  refine ⟨θ, θ', (hAm (Nat.zero_le K)).trans_lt (h1 K), (h2 K).trans_le (hBm (Nat.zero_le K)), ⟨u, R', ⟨(C.val _ _ _ R').1 u3, fun j hj => ?_⟩, D.lim.off⟩,
    ⟨m, LK.per⟩, m', LK.per'⟩
  exact hS.2 j (R'.mono hc R (h1 K).le (h2 K).le hj)

include hcl in
/-- **No classes modulo `d`**, if all fixed points of `f^d` are repelling. -/
theorem CycleClasses.false_of_repelling : False := by
  have hn : 1 ≤ d := by have := C.two; omega
  have h21 : (1 : ℝ) < 2 ^ d := one_lt_pow₀ (by norm_num) (by omega)
  obtain ⟨a, b, v, R, hS, O⟩ := C.exists_outer_charPair hc
  obtain ⟨θ, θ', -, -, G, h1, h2⟩ := GoodPair.exists_fixed_pair C hc hcl hrep ⟨v, R, hS, O⟩
  have key : ∀ (k : ℕ) (θ θ' : ℝ), GoodPair c ζ d θ θ' → (∃ j : ℤ, (2 : ℝ) ^ d * θ = θ + j) → (∃ j : ℤ, (2 : ℝ) ^ d * θ' = θ' + j) →
      (2 ^ d - 1) * (θ' - θ) = k → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro θ θ' G _ _ hk
      obtain ⟨ϑ, ϑ', h3, h4, G', ⟨j, hj⟩, j', hj'⟩ := GoodPair.exists_fixed_pair C hc hcl hrep G
      have hlt : ϑ < ϑ' := by obtain ⟨v, R, -⟩ := G'; exact R.lt
      have e : (2 ^ d - 1) * (ϑ' - ϑ) = ((j' - j : ℤ) : ℝ) := by push_cast; linear_combination hj' - hj
      have h5 : (0 : ℝ) < ((j' - j : ℤ) : ℝ) := by rw [← e]; exact mul_pos (by linarith) (by linarith)
      have h5 : 0 < j' - j := by exact_mod_cast h5
      obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le h5.le
      have e' : (2 ^ d - 1) * (ϑ' - ϑ) = (k' : ℝ) := by rw [e, hk']; simp
      refine ih k' ?_ ϑ ϑ' G' ⟨j, hj⟩ ⟨j', hj'⟩ e'
      have : (k' : ℝ) < k := by rw [← e', ← hk]; exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
      exact_mod_cast this
  obtain ⟨j, hj⟩ := h1
  obtain ⟨j', hj'⟩ := h2
  have hlt : θ < θ' := by obtain ⟨v, R, -⟩ := G; exact R.lt
  have e : (2 ^ d - 1) * (θ' - θ) = ((j' - j : ℤ) : ℝ) := by push_cast; linear_combination hj' - hj
  have h5 : (0 : ℝ) < ((j' - j : ℤ) : ℝ) := by rw [← e]; exact mul_pos (by linarith) (by linarith)
  have h5 : 0 < j' - j := by exact_mod_cast h5
  obtain ⟨k', hk'⟩ := Int.eq_ofNat_of_zero_le h5.le
  exact key k' θ θ' G ⟨j, hj⟩ ⟨j', hj'⟩ (by rw [e, hk']; simp)

end Fixed

/-! ## The theorem -/

/-- **Rational rays separate the points of a cycle with the multiplier `1`** of the exact period `n ≥ 2`. -/
theorem exists_classes_eq (hc : c ∈ MandelbrotSet) (P : ParaPt c ζ n) (hn : 2 ≤ n) (hmin : Function.minimalPeriod (fc c) ζ = n)
    (hval : ∀ a b v, RepPair c a b v → (PtSide (psiU c) a b v c ↔ PtSide (psiU c) a b v ζ)) : CycleClasses c ζ n := by
  obtain ⟨d, hd, hdn, hsame, hC⟩ := exists_classes hc P hval
  rcases hd.eq_or_lt with rfl | hd2
  · exact (false_of_one hc P hn hmin hval (hsame 0 1 (Nat.modEq_one))).elim
  rcases hdn.eq_or_lt with rfl | hlt
  · exact hC hn
  refine ((hC hd2).false_of_repelling hc (mem_closure_compl_of_parabolic P.pos hmin P.mult) fun p hp => P.repelling hd hp fun i hi => ?_).elim
  have h1 : (fc c)^[d] ((fc c)^[i] ζ) = (fc c)^[i] ζ := by rw [hi, hp]
  rw [← Function.iterate_add_apply] at h1
  have h2 := (iterate_eq_iff_modEq P.pos hmin (d + i) i).1 h1
  have h3 : d ≡ 0 [MOD n] := Nat.ModEq.add_right_cancel' i (by simpa using h2)
  rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hlt] at h3; omega

/-- **Lemma T at every primitive root.** Let `f_c` have a point of the exact period `n ≥ 2` with the multiplier `1`. Then Lemma T holds at `c`. -/
theorem nonempty_parameterRealization_of_primitive {z₀ : ℂ} (hn : 2 ≤ n) (hmin : Function.minimalPeriod (fc c) z₀ = n)
    (hd : deriv ((fc c)^[n]) z₀ = 1) (β : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet c β) := by
  have hn1 : 1 ≤ n := by omega
  have hz : (fc c)^[n] z₀ = z₀ := by rw [← hmin]; exact Function.iterate_minimalPeriod
  have P₀ : ParaPt c z₀ n := ⟨hn1, hz, hd⟩
  have hc : c ∈ MandelbrotSet := P₀.inBasin_zero.mem_K P₀
  obtain ⟨i₀, hi₀⟩ := exists_value_point hc P₀
  have P : ParaPt c ((fc c)^[i₀] z₀) n := ⟨hn1, iterate_cycle hz i₀, by rw [deriv_iterate_cycle hn1 hz (by rw [hd]; exact one_ne_zero), hd]⟩
  have hmin' : Function.minimalPeriod (fc c) ((fc c)^[i₀] z₀) = n := by
    rw [← hmin]; exact Function.minimalPeriod_apply_iterate ⟨n, hn1, hz⟩ i₀
  have C := exists_classes_eq hc P hn hmin' hi₀
  obtain ⟨t, ⟨l, hl⟩, i, hi⟩ := C.exists_ray_lands P hc hmin'
  refine MLC.Research.nonempty_parameterRealization_of_openBasis (fun ε hε => C.exists_open_connected P hc (t := 2 ^ (n * i - i) * t)
    ⟨2 ^ (n * i - i) * l, by push_cast; linear_combination (2 : ℝ) ^ (n * i - i) * hl⟩ ?_ hε) β
  have h1 := hi.iterate hc (n * i - i)
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hn1), Function.iterate_mul, Function.iterate_fixed P.fix] at h1

/-- **Lemma T at every parameter with an indifferent cycle.** -/
theorem nonempty_parameterRealization_of_indifferent_cycle {z : ℂ} (hn : 1 ≤ n) (hz : (fc c)^[n] z = z) (h1 : ‖deriv ((fc c)^[n]) z‖ = 1)
    (β : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet c β) := by
  set k := Function.minimalPeriod (fc c) z with hk
  have hk1 : 1 ≤ k := Function.minimalPeriod_pos_of_mem_periodicPts ⟨n, hn, hz⟩
  have hkz : (fc c)^[k] z = z := Function.iterate_minimalPeriod
  obtain ⟨j, hj⟩ : k ∣ n := Function.IsPeriodicPt.minimalPeriod_dvd (f := fc c) hz
  have hj0 : j ≠ 0 := fun h => by rw [h, mul_zero] at hj; omega
  have h2 : ‖deriv ((fc c)^[k]) z‖ = 1 := by
    rw [hj, norm_deriv_iterate_mul hkz, norm_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hj0).1 h1
  by_cases h3 : deriv ((fc c)^[k]) z = 1
  · rcases hk1.eq_or_lt with h4 | h4
    · rw [← h4, deriv_iterate_one_fc] at h3
      rw [← h4, Function.iterate_one, fc_eq] at hkz
      have h5 : z = 1 / 2 := by linear_combination h3 / 2
      have h6 : c = 1 / 4 := by rw [h5] at hkz; linear_combination hkz
      rw [h6]; exact nonempty_parameterRealization_quarter β
    · exact nonempty_parameterRealization_of_primitive h4 rfl h3 β
  · exact nonempty_parameterRealization_of_multiplier_ne_one hk1 rfl h2 h3 β

end

end MLC.Quadratic
