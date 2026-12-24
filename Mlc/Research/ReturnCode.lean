import Mlc.Research.CyclePullback
import Mlc.Research.OddPull

/-!
# Codes of angles and sides along a parabolic cycle

This file follows the pull-back of a characteristic pair `(a, b)` along a parabolic cycle (`exists_return_ind`) and carries three statements on the arcs along
(`ArcCode`). Let `φ ∈ (a, b)`, and let an angle `t` have the same code as the arcs, with respect to `φ/2`, `φ/2 + 1/2`.

* `inn`: if the last image of `t` is in `(a, b)`, `t` is in one of the two arcs.
* `cut`: if the last image is in `[b, a + 1]`, `t` is in one of the two cut sides, and the last digit of the code decides in which one.
* `sect`: if two rays at a periodic repelling point `p` are in the arcs, the sector between them at `p` that contains the point `ζ_i` of the cycle is mapped
  to the sector between the images that contains the image of `ζ_i` (`CSide`). The steps are `cside_short` and, at the critical point, `cside_critical`.

By hand: elementary; no source was used. No improvement on the literature.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c ζ p q : ℂ} {N d i : ℕ} {a b x y x' y' φ e f g h s t u : ℝ} {v w w' : ℂ}

/-! ## Halves -/

lemma SameHalf.symm (H : SameHalf φ s t) : SameHalf φ t s := by
  obtain ⟨k, l, κ, hκ, h1, h2⟩ := H; exact ⟨l, k, κ, hκ, h2, h1⟩

lemma SameHalf.trans (H : SameHalf φ s t) (H' : SameHalf φ t u) : SameHalf φ s u := by
  obtain ⟨k, l, κ, hκ, h1, h2⟩ := H
  obtain ⟨k', l', κ', hκ', h1', h2'⟩ := H'
  have key : κ = κ' := by
    have e1 : ((2 * (l - k') - 1 : ℤ) : ℝ) < 2 * (κ - κ') := by push_cast; linarith [h2.1, h2.2, h1'.1, h1'.2]
    have e2 : 2 * (κ - κ') < ((2 * (l - k') + 1 : ℤ) : ℝ) := by push_cast; linarith [h2.1, h2.2, h1'.1, h1'.2]
    rcases hκ with rfl | rfl <;> rcases hκ' with rfl | rfl
    · rfl
    · exfalso
      have e1 : 2 * (l - k') - 1 < -1 := by exact_mod_cast (by push_cast at e1 ⊢; linarith : ((2 * (l - k') - 1 : ℤ) : ℝ) < ((-1 : ℤ) : ℝ))
      have e2 : -1 < 2 * (l - k') + 1 := by exact_mod_cast (by push_cast at e2 ⊢; linarith : ((-1 : ℤ) : ℝ) < ((2 * (l - k') + 1 : ℤ) : ℝ))
      omega
    · exfalso
      have e1 : 2 * (l - k') - 1 < 1 := by exact_mod_cast (by push_cast at e1 ⊢; linarith : ((2 * (l - k') - 1 : ℤ) : ℝ) < ((1 : ℤ) : ℝ))
      have e2 : 1 < 2 * (l - k') + 1 := by exact_mod_cast (by push_cast at e2 ⊢; linarith : ((1 : ℤ) : ℝ) < ((2 * (l - k') + 1 : ℤ) : ℝ))
      omega
    · rfl
  exact ⟨k, l', κ, hκ, h1, key ▸ h2'⟩

lemma SameHalf.shift (H : SameHalf φ s t) {s' t' : ℝ} (h1 : ∃ k : ℤ, s' = s + k) (h2 : ∃ k : ℤ, t' = t + k) : SameHalf φ s' t' := by
  obtain ⟨k, rfl⟩ := h1
  obtain ⟨l, rfl⟩ := h2
  exact H.add_int k l

/-- The halves of the angles in `(φ + l, φ + l + 1)` are in one half. -/
lemma sameHalf_div {l : ℤ} (h1 : φ + l < s) (h2 : s < φ + l + 1) (h3 : φ + l < t) (h4 : t < φ + l + 1) : SameHalf φ (s / 2) (t / 2) := by
  rcases Int.even_or_odd' l with ⟨m, rfl | rfl⟩ <;> push_cast at h1 h2 h3 h4
  · exact ⟨-m, -m, 0, Or.inl rfl, by push_cast; constructor <;> linarith, by push_cast; constructor <;> linarith⟩
  · exact ⟨-m, -m, 1 / 2, Or.inr rfl, by push_cast; constructor <;> linarith, by push_cast; constructor <;> linarith⟩

lemma not_sameHalf_add_half : ¬ SameHalf φ s (s + 1 / 2) := by
  rintro ⟨k, l, κ, -, h1, h2⟩
  have e1 : ((2 * (l - k) : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith [h1.1, h1.2, h2.1, h2.2]
  have e2 : ((-2 : ℤ) : ℝ) < ((2 * (l - k) : ℤ) : ℝ) := by push_cast; linarith [h1.1, h1.2, h2.1, h2.2]
  have e1 := Int.cast_lt.1 e1
  have e2 := Int.cast_lt.1 e2
  omega

/-- The two halves of an angle modulo `1`. -/
lemma div_cases (t : ℝ) (l : ℤ) : (∃ m : ℤ, t + m = (2 * t + l) / 2) ∨ ∃ m : ℤ, t + m = (2 * t + l) / 2 + 1 / 2 := by
  rcases Int.even_or_odd' l with ⟨m, rfl | rfl⟩
  · exact Or.inl ⟨m, by push_cast; ring⟩
  · exact Or.inr ⟨m + 1, by push_cast; ring⟩

/-- An angle in the half of `s/2` whose double is `s` modulo `1`. -/
lemma eq_div_of_sameHalf {l l' : ℤ} (h1 : φ + l < 2 * t + l') (h2 : 2 * t + l' < φ + l + 1) (h3 : φ + l < s) (h4 : s < φ + l + 1)
    (H : SameHalf φ t (s / 2)) : ∃ m : ℤ, t + m = (2 * t + l') / 2 := by
  refine (div_cases t l').resolve_right ?_
  rintro ⟨m, hm⟩
  have h5 := sameHalf_div h3 h4 h1 h2
  have h6 := (H.trans h5).symm.shift (s' := (2 * t + l') / 2) (t' := (2 * t + l') / 2 + 1 / 2) ⟨0, by simp⟩ ⟨m, hm.symm⟩
  exact not_sameHalf_add_half h6

/-! ## Sectors at a periodic point -/

/-- `p` is a repelling periodic point. -/
def RepPer (c p : ℂ) : Prop := ∃ Q, 1 ≤ Q ∧ (fc c)^[Q] p = p ∧ 1 < ‖deriv ((fc c)^[Q]) p‖

/-- A periodic ray at `p`. -/
def PerRay (c p : ℂ) (t : ℝ) : Prop := Lands c t p ∧ ∃ Q, 1 ≤ Q ∧ ∃ j : ℤ, (2 : ℝ) ^ Q * t = t + j

lemma RepPer.map (h : RepPer c p) : RepPer c (fc c p) := by
  obtain ⟨Q, hQ, h1, h2⟩ := h
  refine ⟨Q, hQ, iterate_cycle h1 1, ?_⟩
  rw [show fc c p = (fc c)^[1] p from rfl, deriv_iterate_cycle hQ h1 (norm_pos_iff.1 (by linarith))]; exact h2

lemma PerRay.map (hc : c ∈ MandelbrotSet) (h : PerRay c p t) : PerRay c (fc c p) (2 * t) := by
  obtain ⟨h1, Q, hQ, j, hj⟩ := h
  exact ⟨tendsto_dynRay_double hc h1, Q, hQ, 2 * j, by push_cast; linear_combination 2 * hj⟩

lemma PerRay.add_int (h : PerRay c p t) (k : ℤ) : PerRay c p (t + k) := by
  obtain ⟨h1, Q, hQ, j, hj⟩ := h
  exact ⟨h1.add_int k, Q, hQ, j + (2 ^ Q - 1) * k, by push_cast; linear_combination hj⟩

/-- Two periodic rays at a repelling point are a repelling pair. -/
lemma RepPer.pair (hp : RepPer c p) (he : PerRay c p e) (hf : PerRay c p f) (h1 : e < f) (h2 : f < e + 1) : RepPair c e f p := by
  obtain ⟨Q, hQ, h3, h4⟩ := hp
  obtain ⟨h5, M, hM, j, hj⟩ := he
  obtain ⟨h6, M', hM', j', hj'⟩ := hf
  obtain ⟨l, hl⟩ := exists_period_mul (θ := e) ⟨j, hj⟩ (Q * M')
  obtain ⟨l', hl'⟩ := exists_period_mul (θ := f) ⟨j', hj'⟩ (Q * M)
  have hP : 1 ≤ M * (Q * M') := Nat.mul_pos hM (Nat.mul_pos hQ hM')
  refine ⟨h1, h2, h5, h6, 0, M * (Q * M'), l, l', hP, by simpa using hl, ?_, ?_⟩
  · rw [show M * (Q * M') = M' * (Q * M) by ring]; simpa using hl'
  · rw [show M * (Q * M') = Q * (M * M') by ring, Function.iterate_zero, id, norm_deriv_iterate_mul h3, norm_pow]
    exact one_lt_pow₀ h4 (Nat.mul_pos hM hM').ne'

/-- `q` is in the sector at `p` from the ray `e` to the ray `f`. -/
def CSide (c : ℂ) (e f : ℝ) (p q : ℂ) : Prop := ∃ l : ℤ, e < f + l ∧ f + l < e + 1 ∧ PtSide (psiU c) e (f + l) p q

lemma CSide.shift (H : CSide c e f p q) {e' f' : ℝ} (h1 : ∃ k : ℤ, e' = e + k) (h2 : ∃ k : ℤ, f' = f + k) : CSide c e' f' p q := by
  obtain ⟨k, rfl⟩ := h1
  obtain ⟨m, rfl⟩ := h2
  obtain ⟨l, h1, h2, h3⟩ := H
  refine ⟨l + k - m, by push_cast; linarith, by push_cast; linarith, ?_⟩
  have := h3.add_int k
  rwa [show f + (m : ℝ) + ((l + k - m : ℤ) : ℝ) = f + l + k by push_cast; ring]

/-- The sector from `e` to `f` and the sector from `f` to `e` are disjoint. -/
lemma CSide.not_symm (hc : c ∈ MandelbrotSet) (hp : RepPer c p) (he : PerRay c p e) (hf : PerRay c p f) (H : CSide c e f p q) :
    ¬ CSide c f e p q := by
  obtain ⟨l, h1, h2, h3⟩ := H
  intro H'
  obtain ⟨l', h1', h2', h3'⟩ := H'.shift (e' := f + l) (f' := e) ⟨l, rfl⟩ ⟨0, by simp⟩
  have e1 : (0 : ℝ) < l' := by linarith
  have e2 : (l' : ℝ) < 2 := by linarith
  have e1 : 0 < l' := by exact_mod_cast e1
  have e2 : l' < 2 := by exact_mod_cast e2
  obtain rfl : l' = 1 := by omega
  rw [Int.cast_one] at h3'
  exact (hp.pair he (hf.add_int l) h1 h2).not_both hc h3 h3'

section Sides

variable (hc : c ∈ MandelbrotSet) (P : ParaPt c ζ N) (hp : RepPer c p) (he : PerRay c p e) (hf : PerRay c p f) (hq : InBasin c ζ N q)
include hc P hp he hf hq

/-- **A step off the critical point**: the point and the rays are on a short side `(g, h)`. -/
lemma cside_short (L : RepPair c g h w) (hgh : h < g + 1 / 2) (hL : PtSide (psiU c) g h w q) (h1 : g < e ∧ e < h) (h2 : g < f ∧ f < h)
    (H : CSide c e f p q) : CSide c (2 * e) (2 * f) (fc c p) (fc c q) := by
  obtain ⟨l, l1, l2, h3⟩ := H
  rcases lt_trichotomy e f with hef | hef | hef
  · have e1 : (l : ℝ) < 1 := by linarith
    have e2 : (-1 : ℝ) < l := by linarith
    have e1 : l < 1 := by exact_mod_cast e1
    have e2 : -1 < l := by exact_mod_cast e2
    obtain rfl : l = 0 := by omega
    simp only [Int.cast_zero, add_zero] at h3
    have R := hp.pair he hf hef (by linarith)
    refine ⟨0, by push_cast; linarith, by push_cast; linarith, ?_⟩
    simpa using R.side_map hc (by linarith) h3
  · subst hef
    have e1 : (0 : ℝ) < l := by linarith
    have e2 : (l : ℝ) < 1 := by linarith
    have e1 : 0 < l := by exact_mod_cast e1
    have e2 : l < 1 := by exact_mod_cast e2
    omega
  · have e1 : (0 : ℝ) < l := by linarith
    have e2 : (l : ℝ) < 2 := by linarith
    have e1 : 0 < l := by exact_mod_cast e1
    have e2 : l < 2 := by exact_mod_cast e2
    obtain rfl : l = 1 := by omega
    rw [Int.cast_one] at h3
    have R := hp.pair hf he hef (by linarith)
    refine ⟨1, by push_cast; linarith, by push_cast; linarith, ?_⟩
    rw [Int.cast_one]
    refine ((R.double hc (by linarith)).side_or hc P (hq.iterate 1)).resolve_left fun h4 => ?_
    rcases R.side_lift hc (by linarith) h4 with h5 | h5
    · exact R.not_both hc h5 h3
    · exact L.not_neg hc hgh hL (R.mono hc L h2.1.le h1.2.le h5)

/-- **The step at the critical point**: no repelling pair has the image of the point on its side, but not `c`. -/
lemma cside_critical (hcl : ∀ a b v, RepPair c a b v → PtSide (psiU c) a b v (fc c q) → PtSide (psiU c) a b v c)
    (H : CSide c e f p q) : CSide c (2 * e) (2 * f) (fc c p) (fc c q) := by
  obtain ⟨l, l1, l2, h3⟩ := H
  have R := hp.pair he (hf.add_int l) l1 l2
  rcases lt_trichotomy (f + l) (e + 1 / 2) with h | h | h
  · refine ⟨2 * l, by push_cast; linarith, by push_cast; linarith, ?_⟩
    have := R.side_map hc h h3
    rwa [show 2 * f + ((2 * l : ℤ) : ℝ) = 2 * (f + l) by push_cast; ring]
  · exact (R.iterate_ne_zero hc P 0 (landing_eq_zero_of_half hc R.left (h ▸ R.right))).elim
  · have D := R.opp.double hc (by linarith)
    refine ⟨2 * l - 1, by push_cast; linarith, by push_cast; linarith, ?_⟩
    have h4 := ((D.side_or hc P (hq.iterate 1)).resolve_left fun h4 =>
      not_side_double hc R.opp.lt (by linarith) R.opp.left R.opp.right (hcl _ _ _ D h4)).add_int (-2)
    push_cast at h4 ⊢
    rwa [show 2 * (e + 1) + -2 = 2 * e by ring, show 2 * (f + (l : ℝ)) + 1 + -2 = 2 * f + (2 * l - 1) by ring] at h4

end Sides

/-! ## The invariant -/

/-- The angle `t` is in one of the two arcs modulo `1`. -/
def InArcs (x y x' y' t : ℝ) : Prop := ∃ l : ℤ, (x < t + l ∧ t + l < y) ∨ (x' < t + l ∧ t + l < y')

/-- The statements on the arcs after `i` steps of the pull-back. -/
structure ArcCode (c ζ : ℂ) (d : ℕ) (a b : ℝ) (i : ℕ) (x y x' y' : ℝ) : Prop where
  half : ∀ φ, a < φ → φ < b → ∀ k, k + 1 < i → SameHalf φ (2 ^ k * x) (2 ^ k * x')
  inn : ∀ φ, a < φ → φ < b → ∀ t, (∃ l : ℤ, a < 2 ^ i * t + l ∧ 2 ^ i * t + l < b) → (∀ k, k + 1 < i → SameHalf φ (2 ^ k * t) (2 ^ k * x)) →
    InArcs x y x' y' t
  cut : ∀ φ, a < φ → φ < b → ∀ t, (∃ l : ℤ, b ≤ 2 ^ i * t + l ∧ 2 ^ i * t + l ≤ a + 1) → (∀ k, k + 1 < i → SameHalf φ (2 ^ k * t) (2 ^ k * x)) →
    (SameHalf φ (2 ^ (i - 1) * t) (2 ^ (i - 1) * x) → ∃ l : ℤ, y' ≤ t + l ∧ t + l ≤ x + 1) ∧
    (SameHalf φ (2 ^ (i - 1) * t) (2 ^ (i - 1) * x') → ∃ l : ℤ, y ≤ t + l ∧ t + l ≤ x')
  sect : ∀ p e f, RepPer c p → PerRay c p e → PerRay c p f → InArcs x y x' y' e → InArcs x y x' y' f → (∀ l : ℤ, f ≠ e + l) →
    CSide c e f p ((fc c)^[d - i] ζ) → CSide c (2 ^ i * e) (2 ^ i * f) ((fc c)^[i] p) ((fc c)^[d] ζ)

namespace ArcCode

/-- The arcs in the other order. -/
lemma swap (A : ArcCode c ζ d a b i x y x' y') : ArcCode c ζ d a b i x' y' (x + 1) (y + 1) := by
  have e : ∀ k : ℕ, ∃ m : ℤ, (2 : ℝ) ^ k * (x + 1) = 2 ^ k * x + m := fun k => ⟨2 ^ k, by push_cast; ring⟩
  have r : ∀ s : ℝ, ∃ m : ℤ, s = s + m := fun s => ⟨0, by simp⟩
  have harc : ∀ t, InArcs x' y' (x + 1) (y + 1) t ↔ InArcs x y x' y' t := fun t => by
    constructor
    · rintro ⟨l, h | h⟩
      · exact ⟨l, Or.inr h⟩
      · exact ⟨l - 1, Or.inl (by push_cast; constructor <;> linarith [h.1, h.2])⟩
    · rintro ⟨l, h | h⟩
      · exact ⟨l + 1, Or.inr (by push_cast; constructor <;> linarith [h.1, h.2])⟩
      · exact ⟨l, Or.inl h⟩
  refine ⟨fun φ h1 h2 k hk => (A.half φ h1 h2 k hk).symm.shift (r _) (e k), fun φ h1 h2 t h3 h4 => (harc t).2 (A.inn φ h1 h2 t h3 fun k hk =>
    (h4 k hk).trans (A.half φ h1 h2 k hk).symm), fun φ h1 h2 t h3 h4 => ?_, fun p e f hp he hf h1 h2 => A.sect p e f hp he hf ((harc e).1 h1) ((harc f).1 h2)⟩
  obtain ⟨h5, h6⟩ := A.cut φ h1 h2 t h3 fun k hk => (h4 k hk).trans (A.half φ h1 h2 k hk).symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨l, l1, l2⟩ := h6 h
    exact ⟨l + 1, by push_cast; linarith, by push_cast; linarith⟩
  · obtain ⟨m, hm⟩ := e (i - 1)
    exact h5 (h.shift (r _) ⟨-m, by push_cast; linarith⟩)

/-- The first step. -/
lemma one (C : CycleClasses c ζ N d) (hc : c ∈ MandelbrotSet) (hba : b < a + 1) :
    ArcCode c ζ d a b 1 (a / 2) (b / 2) (a / 2 + 1 / 2) (b / 2 + 1 / 2) := by
  have hd := C.two
  refine ⟨fun _ _ _ k hk => by omega, fun φ h1 h2 t h3 _ => ?_, fun φ h1 h2 t h3 _ => ?_, fun p e f hp he hf _ _ _ H => ?_⟩
  · obtain ⟨l, l1, l2⟩ := h3
    rw [pow_one] at l1 l2
    rcases div_cases t l with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m, Or.inl (by rw [hm]; constructor <;> linarith)⟩
    · exact ⟨m, Or.inr (by rw [hm]; constructor <;> linarith)⟩
  · obtain ⟨l, l1, l2⟩ := h3
    rw [pow_one] at l1 l2
    simp only [Nat.sub_self, pow_zero, one_mul]
    have g1 : φ + ((0 : ℤ) : ℝ) < 2 * t + l := by push_cast; linarith
    have g2 : 2 * t + l < φ + ((0 : ℤ) : ℝ) + 1 := by push_cast; linarith
    have key : SameHalf φ t (a / 2 + 1 / 2) → ∃ m : ℤ, t + m = (2 * t + l) / 2 := fun H =>
      eq_div_of_sameHalf (s := a + 1) g1 g2 (by push_cast; linarith) (by push_cast; linarith) (by rwa [show (a + 1) / 2 = a / 2 + 1 / 2 by ring])
    refine ⟨fun H => ?_, fun H => ?_⟩
    · rcases div_cases t l with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h4 := sameHalf_div (s := 2 * t + l) (t := a + 1) g1 g2 (by push_cast; linarith) (by push_cast; linarith)
        rw [← hm, show (a + 1) / 2 = a / 2 + 1 / 2 by ring] at h4
        exact (not_sameHalf_add_half ((H.symm.shift ⟨0, by simp⟩ ⟨m, rfl⟩).trans h4)).elim
      · exact ⟨m, by rw [hm]; linarith, by rw [hm]; linarith⟩
    · obtain ⟨m, hm⟩ := key H
      exact ⟨m, by rw [hm]; linarith, by rw [hm]; linarith⟩
  · have hz : fc c ((fc c)^[d - 1] ζ) = (fc c)^[d] ζ := by rw [← Function.iterate_succ_apply' (fc c), show (d - 1).succ = d by omega]
    have := cside_critical hc C.para hp he hf (C.para.inBasin (d - 1)) (fun a b v R h => (C.val _ _ _ R).2 (by
      rw [hz] at h
      exact C.same d 0 (by rw [Nat.ModEq, Nat.mod_self, Nat.zero_mod]) _ _ _ R h)) H
    rw [hz] at this
    simpa only [pow_one, Function.iterate_one] using this

/-- **The step.** -/
lemma succ (C : CycleClasses c ζ N d) (hc : c ∈ MandelbrotSet) (R : RepPair c a b v) (hS : Single c ζ d 0 a b v) (O : OffSector a b) {W : ℂ}
    (h1 : 1 ≤ i) (hi : i < d) (T : Quad c ζ N d a b v i x y x' y' w w') (hcs : PtSide (psiU c) y x' w c)
    (L : RepPair c (x' / 2) ((y + 1) / 2) W) (hz : PtSide (psiU c) (x' / 2) ((y + 1) / 2) W ((fc c)^[d - (i + 1)] ζ))
    (A : ArcCode c ζ d a b i x y x' y') : ArcCode c ζ d a b (i + 1) (x' / 2) (y' / 2) ((x + 1) / 2) ((y + 1) / 2) := by
  have g1 := T.lt
  have g2 := T.p₁.lt
  have g3 := T.lt'
  have g4 := T.p₂.lt
  have hsing : ¬ PtSide (psiU c) a b v ((fc c)^[d - i] ζ) := fun h => by
    have := hS.2 _ h
    rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this; omega
  have hop := (R.side_or hc C.para (C.para.inBasin (d - i))).resolve_left hsing
  -- the pair `(a, b)` is in the first cut side
  obtain ⟨k₀, hk1, hk2⟩ : ∃ k : ℤ, y ≤ a + k ∧ b + k ≤ x' := by
    have key : ∀ {p q : ℝ} {u : ℂ} {k : ℤ}, RepPair c p q u → ¬ PtSide (psiU c) p q u ((fc c)^[d - i] ζ) → p ≤ b + k - 1 → a + k ≤ q → False := by
      intro p q u k Q g1 g2 g3
      exact g1 ((R.opp.add_int (k - 1)).mono hc Q (by push_cast; linarith) (by push_cast; linarith) (hop.add_int (k - 1)))
    obtain ⟨k, ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := T.position hc R O
    · exact ⟨k, h2, h3⟩
    · exact (key T.p₁ T.out₁ h2 h3).elim
    · have h4 := (R.add_int k).mono hc T.p₂ h2 h3 (((C.val _ _ _ R).2 hS.1).add_int k)
      exact (T.p₁.not_both hc hcs (T.p₂.mono hc T.p₁.opp (by linarith) (by linarith) h4)).elim
    · exact (key T.p₂ T.out₂ h2 h3).elim
  have pw : ∀ (k : ℕ) (s : ℝ), (2 : ℝ) ^ (k + 1) * (s / 2) = 2 ^ k * s := fun k s => by rw [pow_succ]; ring
  have pw' : ∀ (k : ℕ) (s : ℝ), (2 : ℝ) ^ (k + 1) * s = 2 ^ k * (2 * s) := fun k s => by rw [pow_succ]; ring
  have ei : ∀ s : ℝ, (2 : ℝ) ^ i * s = 2 ^ (i - 1) * (2 * s) := fun s => by rw [← pw', Nat.sub_add_cancel h1]
  have r : ∀ s : ℝ, ∃ m : ℤ, s = s + m := fun s => ⟨0, by simp⟩
  have r1 : ∀ k : ℕ, ∃ m : ℤ, (2 : ℝ) ^ k * (x + 1) = 2 ^ k * x + m := fun k => ⟨2 ^ k, by push_cast; ring⟩
  have r1' : ∀ k : ℕ, ∃ m : ℤ, (2 : ℝ) ^ k * x = 2 ^ k * (x + 1) + m := fun k => ⟨-2 ^ k, by push_cast; ring⟩
  -- the hypothesis on the code of `2t`
  have hcode : ∀ φ, a < φ → φ < b → ∀ t, (∀ k, k + 1 < i + 1 → SameHalf φ (2 ^ k * t) (2 ^ k * (x' / 2))) →
      (∀ k, k + 1 < i → SameHalf φ (2 ^ k * (2 * t)) (2 ^ k * x)) ∧ SameHalf φ t (x' / 2) := by
    intro φ hφ1 hφ2 t h
    refine ⟨fun k hk => ?_, by simpa using h 0 (by omega)⟩
    have := h (k + 1) (by omega)
    rw [pw, pw'] at this
    exact this.trans (A.half φ hφ1 hφ2 k hk).symm
  refine ⟨fun φ hφ1 hφ2 k hk => ?_, fun φ hφ1 hφ2 t h3 h4 => ?_, fun φ hφ1 hφ2 t h3 h4 => ?_, fun p e f hp he hf h3 h4 h5 H => ?_⟩
  · rcases k with _ | k
    · simpa using sameHalf_div (φ := φ) (l := k₀) (s := x') (t := x + 1) (by linarith) (by linarith) (by linarith) (by linarith)
    · rw [pw, pw]
      exact (A.half φ hφ1 hφ2 k (by omega)).symm.shift (r _) (r1 k)
  · obtain ⟨h5, h6⟩ := hcode φ hφ1 hφ2 t h4
    obtain ⟨l, hl⟩ := A.inn φ hφ1 hφ2 (2 * t) (by simpa only [pw'] using h3) h5
    rcases hl with ⟨l1, l2⟩ | ⟨l1, l2⟩
    · obtain ⟨m, hm⟩ := eq_div_of_sameHalf (φ := φ) (l := k₀) (l' := l + 1) (s := x') (by push_cast; linarith) (by push_cast; linarith) (by linarith)
        (by linarith) h6
      push_cast at hm
      exact ⟨m, Or.inr (by rw [hm]; constructor <;> linarith)⟩
    · obtain ⟨m, hm⟩ := eq_div_of_sameHalf (φ := φ) (l := k₀) (l' := l) (s := x') (by linarith) (by linarith) (by linarith) (by linarith) h6
      exact ⟨m, Or.inl (by rw [hm]; constructor <;> linarith)⟩
  · obtain ⟨h5, h6⟩ := hcode φ hφ1 hφ2 t h4
    obtain ⟨h7, h8⟩ := A.cut φ hφ1 hφ2 (2 * t) (by simpa only [pw'] using h3) h5
    rw [Nat.add_sub_cancel, ei, ei (x' / 2), ei ((x + 1) / 2), mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨l, l1, l2⟩ := h8 h
      rcases div_cases t l with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m + 1, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨m, by rw [hm]; linarith, by rw [hm]; linarith⟩
    · obtain ⟨l, l1, l2⟩ := h7 (h.shift (r _) (r1' _))
      obtain ⟨m, hm⟩ := eq_div_of_sameHalf (φ := φ) (l := k₀) (l' := l) (s := x') (by linarith) (by linarith) (by linarith) (by linarith) h6
      exact ⟨m, by rw [hm]; linarith, by rw [hm]; linarith⟩
  · -- the rays in the short side
    have arc : ∀ {s}, InArcs (x' / 2) (y' / 2) ((x + 1) / 2) ((y + 1) / 2) s → ∃ l : ℤ, (x' / 2 < s + l ∧ s + l < (y + 1) / 2) ∧
        InArcs x y x' y' (2 * (s + l)) := by
      rintro s ⟨l, h | h⟩
      · exact ⟨l, ⟨h.1, by linarith [h.2]⟩, 0, Or.inr (by push_cast; constructor <;> linarith [h.1, h.2])⟩
      · exact ⟨l, ⟨by linarith [h.1], h.2⟩, -1, Or.inl (by push_cast; constructor <;> linarith [h.1, h.2])⟩
    obtain ⟨l, hl, hl'⟩ := arc h3
    obtain ⟨m, hm, hm'⟩ := arc h4
    have h6 := cside_short hc C.para hp (he.add_int l) (hf.add_int m) (C.para.inBasin _) L (by linarith) hz hl hm (H.shift ⟨l, rfl⟩ ⟨m, rfl⟩)
    have hfz : fc c ((fc c)^[d - (i + 1)] ζ) = (fc c)^[d - i] ζ := by
      rw [← Function.iterate_succ_apply' (fc c), show (d - (i + 1)).succ = d - i by omega]
    rw [hfz] at h6
    have h7 := A.sect (fc c p) _ _ hp.map ((he.add_int l).map hc) ((hf.add_int m).map hc) hl' hm' (fun j hj => by
      have e1 : (j : ℝ) < 1 := by linarith [hl.1, hl.2, hm.1, hm.2]
      have e2 : (-1 : ℝ) < j := by linarith [hl.1, hl.2, hm.1, hm.2]
      have e1 : j < 1 := by exact_mod_cast e1
      have e2 : -1 < j := by exact_mod_cast e2
      obtain rfl : j = 0 := by omega
      exact h5 (l - m) (by push_cast at hj ⊢; linarith)) h6
    rw [← Function.iterate_succ_apply] at h7
    exact h7.shift ⟨-(2 ^ (i + 1) * l), by push_cast; rw [pow_succ]; ring⟩ ⟨-(2 ^ (i + 1) * m), by push_cast; rw [pow_succ]; ring⟩

/-- The arcs shifted by an integer. -/
lemma of_sub_int {k : ℤ} (A : ArcCode c ζ d a b i (x - k) (y - k) (x' - k) (y' - k)) : ArcCode c ζ d a b i x y x' y' := by
  have r : ∀ s : ℝ, ∃ m : ℤ, s = s + m := fun s => ⟨0, by simp⟩
  have e : ∀ (j : ℕ) (s : ℝ), ∃ m : ℤ, (2 : ℝ) ^ j * s = 2 ^ j * (s - k) + m := fun j s => ⟨2 ^ j * k, by push_cast; ring⟩
  have e' : ∀ (j : ℕ) (s : ℝ), ∃ m : ℤ, (2 : ℝ) ^ j * (s - k) = 2 ^ j * s + m := fun j s => ⟨-(2 ^ j * k), by push_cast; ring⟩
  have harc : ∀ t, InArcs (x - k) (y - k) (x' - k) (y' - k) t ↔ InArcs x y x' y' t := fun t => by
    constructor
    · rintro ⟨l, h⟩
      exact ⟨l + k, h.imp (fun h => by push_cast; constructor <;> linarith [h.1, h.2]) fun h => by push_cast; constructor <;> linarith [h.1, h.2]⟩
    · rintro ⟨l, h⟩
      exact ⟨l - k, h.imp (fun h => by push_cast; constructor <;> linarith [h.1, h.2]) fun h => by push_cast; constructor <;> linarith [h.1, h.2]⟩
  refine ⟨fun φ h1 h2 j hj => (A.half φ h1 h2 j hj).shift (e j _) (e j _), fun φ h1 h2 t h3 h4 => (harc t).1 (A.inn φ h1 h2 t h3 fun j hj =>
    (h4 j hj).shift (r _) (e' j _)), fun φ h1 h2 t h3 h4 => ?_, fun p e f hp he hf h1 h2 => A.sect p e f hp he hf ((harc e).2 h1) ((harc f).2 h2)⟩
  obtain ⟨h5, h6⟩ := A.cut φ h1 h2 t h3 fun j hj => (h4 j hj).shift (r _) (e' j _)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨l, l1, l2⟩ := h5 (h.shift (r _) (e' _ _))
    exact ⟨l + k, by push_cast; linarith, by push_cast; linarith⟩
  · obtain ⟨l, l1, l2⟩ := h6 (h.shift (r _) (e' _ _))
    exact ⟨l + k, by push_cast; linarith, by push_cast; linarith⟩

end ArcCode

/-- **The return with the codes of the arcs.** -/
theorem exists_return_code (C : CycleClasses c ζ N d) (hc : c ∈ MandelbrotSet) (R : RepPair c a b v) (hS : Single c ζ d 0 a b v) (O : OffSector a b) :
    ∃ x y x' y' w w' m m', Return c ζ d a b x y x' y' w w' m m' ∧ ArcCode c ζ d a b d x y x' y' := by
  obtain ⟨x, y, x', y', w, w', m, m', T, k, A⟩ := exists_return_ind C hc R hS O (Φ := ArcCode c ζ d a b) (ArcCode.one C hc R.len)
    (fun _ _ _ _ _ A => A.swap) fun i x y x' y' w w' W h1 hi T hcs L hz A => A.succ C hc R hS O h1 hi T hcs L hz
  exact ⟨x, y, x', y', w, w', m, m', T, A.of_sub_int⟩

end

end MLC.Quadratic
