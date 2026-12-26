import Mathlib.Tactic.Ring
import Mlc.Foundations.FDynTableauComb

/-!
# The tableau of the critical orbit with rings of any depth

`FDynTableauComb.lean` counts the rings `P_p(0) ∖ P_{p+1}(0)`. Here the same is done for the rings
`P_p(0) ∖ P_{p+m}(0)` of a fixed depth `m`, from the same two rules `RuleT` and `RuleA` (section
8.14 of `docs/plans/preperiodic_rays.md`). As there, `h j` is the number of the depths `n` with
`z_j = f^j(0) ∈ P_n(0)`, so `z_j ∈ P_n(0) ⟺ n < h j`.

* `ChildAt h m p N`: `z_N ∈ P_{p+m}(0)`, and `z_j ∉ P_{p+N-j}(0)` for `0 < j < N`. Then `p + N` is a
  *child* of `p`.
* `ExcellentAt h m p`: no `z_j`, `j ≥ 1`, is in `P_p(0) ∖ P_{p+m}(0)`.

The only new hypothesis against `m = 1` is `h r ≤ p` for `0 < r < m`: the points `z_r` with `r < m`
are not in `P_p(0)`. It holds for all large `p` if no `z_r` is in all the pieces at `0`.
The definitions differ a little from `Strict` and `Excellent` for `m = 1`.
-/

namespace MLC.Quadratic

namespace Tableau

/-- `p + N` is a child of `p` for the rings of depth `m`. -/
def ChildAt (h : ℕ → ℕ) (m p N : ℕ) : Prop :=
  1 ≤ N ∧ p + m < h N ∧ ∀ j, 0 < j → j < N → h j + j ≤ p + N

/-- No point of the critical orbit is in the ring `P_p(0) ∖ P_{p+m}(0)`. -/
def ExcellentAt (h : ℕ → ℕ) (m p : ℕ) : Prop :=
  ∀ j, 1 ≤ j → p < h j → p + m < h j

variable {h : ℕ → ℕ} {m p N : ℕ}

/-- **Preimages under `f^N`**: `RuleA` for any number of depths. -/
theorem lift_child (hA : RuleA h) (hN : 1 ≤ N)
    (hd : ∀ j, 0 < j → j < N → h j + j ≤ p + N) {w : ℕ} (hw : 1 ≤ w) (hwq : p + N < h w) :
    ∀ e, p ≤ e → e < h N → e < h (w + N) → e + N < h w := by
  intro e hpe
  induction e, hpe using Nat.le_induction with
  | base => exact fun _ _ => hwq
  | succ e hpe ih =>
    intro h1 h2
    have h3 := ih (by omega) (by omega)
    have := hA e N w hN hw (by omega)
      (fun j h0 hj => by have := hd j h0 hj; omega) (by omega) (by omega)
    omega

/-- **The first return to `P_{p+m}(0)` is a child time.** -/
theorem childAt_first_return (hT : RuleT h) (hp : ∀ r, 0 < r → r < m → h r ≤ p) (hN : 1 ≤ N)
    (hNh : p + m < h N) (hfirst : ∀ i, 0 < i → i < N → h i ≤ p + m) : ChildAt h m p N := by
  refine ⟨hN, hNh, fun i h0 hi => ?_⟩
  by_contra hbig
  have h1 := hfirst i h0 hi
  have h2 := hp (N - i) (by omega) (by omega)
  have key := hT i (N - i) (p + (N - i)) h0 (by omega) (by omega) (by omega)
  rw [show i + (N - i) = N by omega] at key
  have := key.1 (by omega)
  omega

/-- **A child has one parent.** -/
theorem ChildAt.unique {p₁ p₂ N₁ N₂ : ℕ} (h₁ : ChildAt h m p₁ N₁) (h₂ : ChildAt h m p₂ N₂)
    (hsum : p₁ + N₁ = p₂ + N₂) : N₁ = N₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := h₂.2.2 N₁ h₁.1 hlt
    have := h₁.2.1
    omega
  · have := h₁.2.2 N₂ h₂.1 hlt
    have := h₂.2.1
    omega

/-- **A child of an excellent depth is excellent.** -/
theorem ExcellentAt.child (hT : RuleT h) (hA : RuleA h) (hE : ExcellentAt h m p)
    (hS : ChildAt h m p N) : ExcellentAt h m (p + N) := by
  intro w hw hwq
  obtain ⟨hN, hNh, hd⟩ := hS
  have h1 := (hT w N (p + N) hw hN (by omega) hwq).2 (by omega)
  have h2 := hE (w + N) (by omega) (by omega)
  have := lift_child hA hN hd hw hwq (p + m) (by omega) hNh h2
  omega

/-- **If the first child is not excellent, there is a second one.** With the first `z_j` in the ring
of the child `p + N`, the first return to `P_{p+m}(0)` after the time `j` is a child time. -/
theorem exists_second_child_of_not_excellent (hT : RuleT h) (hA : RuleA h)
    (hrec : ∀ B X : ℕ, ∃ j, X ≤ j ∧ B ≤ h j) (hp : ∀ r, 0 < r → r < m → h r ≤ p)
    (hS : ChildAt h m p N) (hfirst : ∀ i, 0 < i → i < N → h i ≤ p + m)
    (hE : ¬ ExcellentAt h m (p + N)) : ∃ t, t ≠ N ∧ ChildAt h m p t := by
  classical
  obtain ⟨hN, hNh, hd⟩ := hS
  have hw : ∃ j, 1 ≤ j ∧ p + N < h j ∧ h j ≤ p + N + m := by
    unfold ExcellentAt at hE
    push Not at hE
    exact hE
  obtain ⟨j, ⟨hj, hj1, hj2⟩, hjmin⟩ : ∃ j, (1 ≤ j ∧ p + N < h j ∧ h j ≤ p + N + m) ∧
      ∀ i, i < j → ¬ (1 ≤ i ∧ p + N < h i ∧ h i ≤ p + N + m) :=
    ⟨Nat.find hw, Nat.find_spec hw, fun i hi => Nat.find_min hw hi⟩
  -- the image of `z_j` is in the ring of `p`
  have hjN1 : p < h (j + N) := by
    have := (hT j N (p + N) hj hN (by omega) hj1).2 (by omega)
    omega
  have hjN2 : h (j + N) ≤ p + m := by
    by_contra hc
    have := lift_child hA hN hd hj hj1 (p + m) (by omega) hNh (by omega)
    omega
  have hex := hrec (p + m + 1) (j + 1)
  obtain ⟨t, ⟨ht1, ht2⟩, htmin⟩ : ∃ t, (j + 1 ≤ t ∧ p + m + 1 ≤ h t) ∧
      ∀ i, i < t → ¬ (j + 1 ≤ i ∧ p + m + 1 ≤ h i) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  -- `t > j + N`
  have htN : j + N < t := by
    by_contra hc
    have hne : t ≠ j + N := by rintro rfl; omega
    obtain ⟨i, rfl⟩ : ∃ i, t = j + i := ⟨t - j, by omega⟩
    by_cases hr : m ≤ N - i
    · have h1 := (hT j i (p + m + i) hj (by omega) (by omega) (by omega)).1 (by omega)
      have := hfirst i (by omega) (by omega)
      omega
    · have h1 := (hT j i (p + N) hj (by omega) (by omega) (by omega)).1 (by omega)
      have h2 := hT i (N - i) (p + (N - i)) (by omega) (by omega) (by omega) (by omega)
      rw [show i + (N - i) = N by omega] at h2
      have h3 := h2.1 (by omega)
      have := hp (N - i) (by omega) (by omega)
      omega
  -- the short times after `j + N`
  have hstar : t < j + N + m → h (j + N) ≤ p + (t - j - N) := by
    intro hlt
    by_contra hc
    have h2 := hT (j + N) (t - j - N) (p + (t - j - N)) (by omega) (by omega) (by omega) (by omega)
    rw [show j + N + (t - j - N) = t by omega] at h2
    have h3 := h2.1 (by omega)
    have := hp (t - j - N) (by omega) (by omega)
    omega
  -- `z_j` is not too deep for the time `t`
  have hjt : h j + j ≤ p + t := by
    by_contra hc
    by_cases hr : j + N + m ≤ t
    · omega
    · have h1 := (hT j N (p + (t - j)) hj hN (by omega) (by omega)).2 (by omega)
      have := hstar (by omega)
      omega
  refine ⟨t, by omega, by omega, by omega, fun i h0 hi => ?_⟩
  by_contra hbig
  rcases lt_trichotomy i j with hlt | heq | hgt
  · obtain ⟨l, rfl⟩ : ∃ l, j = i + l := ⟨j - i, by omega⟩
    have h1 := (hT i l (p + N + l) h0 (by omega) (by omega) (by omega)).1 (by omega)
    have h2 : p + N + m < h l := by
      by_contra hc
      exact hjmin l (by omega) ⟨by omega, by omega, by omega⟩
    by_cases hr : i + l + N + m ≤ t
    · have := (hT i l (p + N + m + l) h0 (by omega) (by omega) (by omega)).2 (by omega)
      omega
    · have := (hT i l (p + (t - i)) h0 (by omega) (by omega) (by omega)).2 (by omega)
      omega
  · subst heq
    omega
  · have h1 : h i ≤ p + m := by
      by_contra hc
      exact htmin i hi ⟨by omega, by omega⟩
    have h2 := hT i (t - i) (p + (t - i)) h0 (by omega) (by omega) (by omega)
    rw [show i + (t - i) = t by omega] at h2
    have h3 := h2.1 (by omega)
    have := hp (t - i) (by omega) (by omega)
    omega

/-- **An excellent depth has two children.** If the first return `N` were the only child time, the
returns would be the multiples of `N`, and `z_N` would be in all the pieces at `0`. -/
theorem ExcellentAt.exists_second_child (hT : RuleT h) (hA : RuleA h)
    (hrec : ∀ B X : ℕ, ∃ j, X ≤ j ∧ B ≤ h j) (hE : ExcellentAt h m p)
    (hS : ChildAt h m p N) (hfirst : ∀ i, 0 < i → i < N → h i ≤ p + m) :
    ∃ t, t ≠ N ∧ ChildAt h m p t := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨hN, hNh, hd⟩ := hS
  have claim : ∀ k : ℕ, (∀ i, 0 < i → i ≤ (k + 1) * N → (p < h i ↔ N ∣ i)) ∧ p + k * N < h N := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i h0 hi => ?_, by omega⟩
      rcases Nat.lt_or_ge i N with hlt | hge
      · constructor
        · intro hc
          have := hE i h0 hc
          have := hfirst i h0 hlt
          omega
        · intro hc
          have := Nat.le_of_dvd h0 hc
          omega
      · have : i = N := by omega
        subst this
        exact ⟨fun _ => dvd_rfl, fun _ => by omega⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      -- the next return
      have hex := hrec (p + 1) ((k + 1) * N + 1)
      obtain ⟨t, ⟨ht1, ht2⟩, htmin⟩ : ∃ t, ((k + 1) * N + 1 ≤ t ∧ p + 1 ≤ h t) ∧
          ∀ i, i < t → ¬ ((k + 1) * N + 1 ≤ i ∧ p + 1 ≤ h i) :=
        ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
      have hkN : N ≤ (k + 1) * N := Nat.le_mul_of_pos_left N (by omega)
      obtain ⟨i₀, h0, hi₀, hbig⟩ : ∃ i, 0 < i ∧ i < t ∧ p + t < h i + i := by
        by_contra hc
        push Not at hc
        exact hno t (by omega) ⟨by omega, hE t (by omega) (by omega), hc⟩
      have hi₀k : i₀ ≤ (k + 1) * N := by
        by_contra hc
        exact htmin i₀ hi₀ ⟨by omega, by omega⟩
      obtain ⟨i, rfl⟩ := (ih1 i₀ h0 hi₀k).1 (by omega)
      have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · simp at h0
        · exact hi
      have hik : i ≤ k + 1 := by
        rw [Nat.mul_comm] at hi₀k
        exact Nat.le_of_mul_le_mul_right hi₀k (by omega)
      obtain ⟨b, hb⟩ : ∃ b, k + 1 = i + b := ⟨k + 1 - i, by omega⟩
      have e1 : (k + 1) * N = N * i + N * b := by rw [hb]; ring
      have e2 : N * (b + 1) = N * b + N := by ring
      have e3 : (k + 1 + 1) * N = N * i + N * (b + 1) := by rw [hb]; ring
      have hiN : N ≤ N * i := Nat.le_mul_of_pos_right N hi1
      -- the returns after `N * i` are those of `0`
      have hsh : ∀ l, 1 ≤ l → l ≤ t - N * i → (p < h (N * i + l) ↔ p < h l) := by
        intro l hl hlt
        have := hT (N * i) l (p + l) h0 hl (by omega) (by omega)
        rwa [Nat.add_sub_cancel] at this
      have hret : p < h (N * (b + 1)) := (ih1 _ (by omega) (by omega)).2 (Dvd.intro _ rfl)
      have ht : t = N * i + N * (b + 1) := by
        rcases lt_trichotomy t (N * i + N * (b + 1)) with hlt | heq | hgt
        · exfalso
          have h1 := (hsh (t - N * i) (by omega) le_rfl).1
            (by rw [show N * i + (t - N * i) = t by omega]; omega)
          have h2 := (ih1 (t - N * i) (by omega) (by omega)).1 h1
          obtain ⟨a, ha⟩ := h2
          have h3 : b < a := by
            by_contra hc
            have := Nat.mul_le_mul_left N (not_lt.1 hc)
            omega
          have := Nat.mul_le_mul_left N (show b + 1 ≤ a by omega)
          omega
        · exact heq
        · exfalso
          have h1 := (hsh (N * (b + 1)) (by omega) (by omega)).2 hret
          exact htmin _ hgt ⟨by omega, by omega⟩
      -- the multiples of `N` are deep
      have hdeep : ∀ a d, 1 ≤ a → a + d = k + 1 → p + N * d < h (N * a) := by
        intro a
        induction a with
        | zero => intro d h1; omega
        | succ a iha =>
          intro d _ had
          rcases Nat.eq_zero_or_pos a with rfl | ha
          · have : d = k := by omega
            subst this
            rw [Nat.mul_comm N d]
            simpa using ih2
          · have h1 := iha (d + 1) ha (by omega)
            have e4 : N * (d + 1) = N * d + N := by ring
            have e5 : k * N = N * a + N * d := by
              rw [show k = a + d by omega]; ring
            have e6 : N * (a + 1) = N + N * a := by ring
            have hNa : N ≤ N * a := Nat.le_mul_of_pos_right N ha
            have h2 := (hT N (N * a) (N * a + (p + N * d)) hN (by omega) (by omega)
              (by omega)).2 (by omega)
            rw [e6]
            omega
      -- the descent from `N * i` to `N`
      have hdown : ∀ a d, 1 ≤ a → 1 ≤ d → a + d = k + 2 → p + N * d < h (N * a) →
          p + N * (k + 1) < h N := by
        intro a
        induction a with
        | zero => intro d h1; omega
        | succ a iha =>
          intro d _ hd1 had hh
          rcases Nat.eq_zero_or_pos a with rfl | ha
          · have : d = k + 1 := by omega
            subst this
            simpa using hh
          · refine iha (d + 1) ha (by omega) (by omega) ?_
            have h1 := hdeep a d ha (by omega)
            have e4 : N * (d + 1) = N * d + N := by ring
            have e5 : k * N = N * d + N * (a - 1) := by
              rw [show k = d + (a - 1) by omega]; ring
            have e6 : N * (a + 1) = N * a + N := by ring
            rw [e6] at hh
            have hNa : N ≤ N * a := Nat.le_mul_of_pos_right N ha
            have hNd : N ≤ N * d := Nat.le_mul_of_pos_right N hd1
            have := lift_child hA hN hd (w := N * a) (by omega) (by omega) (p + N * d)
              (by omega) (by omega) hh
            omega
      have hlast : p + N * (k + 1) < h N :=
        hdown i (b + 1) hi1 (by omega) (by omega) (by omega)
      refine ⟨fun l hl0 hl => ?_, by rw [Nat.mul_comm]; exact hlast⟩
      rcases Nat.lt_or_ge ((k + 1) * N) l with hgt | hle
      · rcases Nat.lt_or_ge l t with hlt | hge
        · constructor
          · intro hc
            exact absurd ⟨by omega, by omega⟩ (htmin l hlt)
          · rintro ⟨a, rfl⟩
            exfalso
            have h3 : k + 1 < a := by
              by_contra hc
              have := Nat.mul_le_mul_left N (not_lt.1 hc)
              rw [Nat.mul_comm N (k + 1)] at this
              omega
            have := Nat.mul_le_mul_left N (show k + 1 + 1 ≤ a by omega)
            rw [Nat.mul_comm N (k + 1 + 1)] at this
            omega
        · have : l = t := by omega
          subst this
          refine ⟨fun _ => ?_, fun _ => by omega⟩
          rw [ht, ← Nat.mul_add]
          exact Dvd.intro _ rfl
      · exact ih1 l hl0 hle
  have h1 := (claim (h N)).2
  have h2 : h N ≤ h N * N := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- **Two children, or an excellent child**: the first return is a child time, and there is a second
one if `p` is excellent or if the first child is not. -/
theorem exists_two_childAt (hT : RuleT h) (hA : RuleA h)
    (hrec : ∀ B X : ℕ, ∃ j, X ≤ j ∧ B ≤ h j) (hp : ∀ r, 0 < r → r < m → h r ≤ p) :
    ∃ N, ChildAt h m p N ∧
      (ExcellentAt h m p ∨ ¬ ExcellentAt h m (p + N) → ∃ t, t ≠ N ∧ ChildAt h m p t) := by
  classical
  have hex := hrec (p + m + 1) 1
  obtain ⟨N, ⟨hN, hNh⟩, hmin⟩ : ∃ N, (1 ≤ N ∧ p + m + 1 ≤ h N) ∧
      ∀ i, i < N → ¬ (1 ≤ i ∧ p + m + 1 ≤ h i) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hfirst : ∀ i, 0 < i → i < N → h i ≤ p + m := by
    intro i h0 hi
    by_contra hc
    exact hmin i hi ⟨h0, by omega⟩
  have hS := childAt_first_return hT hp hN (by omega) hfirst
  refine ⟨N, hS, ?_⟩
  rintro (hE | hE)
  · exact hE.exists_second_child hT hA hrec hS hfirst
  · exact exists_second_child_of_not_excellent hT hA hrec hp hS hfirst hE

open scoped ENNReal in
/-- **The sum over a set of depths that children inherit diverges**, for the rings of any depth `m`.
Let `w` be weights such that a child of a depth in `G` has at least half the weight of its parent. If
`G` contains a depth `q` such that no `z_r`, `0 < r < m`, is in `P_q(0)`, then `∑ w = ∞`, and only the
depths in `G` are used. -/
theorem tableau_depth_tsum_top (hT : RuleT h) (hA : RuleA h)
    (hrec : ∀ B X : ℕ, ∃ j, X ≤ j ∧ B ≤ h j) {w : ℕ → ℝ≥0∞} (G : ℕ → Prop) {q : ℕ}
    (hG : ∀ p N, q ≤ p → G p → ChildAt h m p N → G (p + N))
    (hhalf : ∀ p N, q ≤ p → G p → ChildAt h m p N → w p ≤ 2 * w (p + N))
    (hw : ∀ d, G d → w d ≠ 0) (hq : ∀ r, 0 < r → r < m → h r ≤ q) (hGq : G q) :
    ∑' d, w d = ⊤ := by
  have hq' : ∀ p, q ≤ p → ∀ r, 0 < r → r < m → h r ≤ p :=
    fun p hp r h0 hr => (hq r h0 hr).trans hp
  by_cases hE : ∃ e, q ≤ e ∧ G e ∧ ExcellentAt h m e
  · obtain ⟨e, he, hGe, hEx⟩ := hE
    refine tsum_modulus_eq_top_of_binary_family
      (Child := fun p q' => q ≤ p ∧ G p ∧ ∃ N, ChildAt h m p N ∧ q' = p + N)
      (S := fun p => q ≤ p ∧ G p ∧ ExcellentAt h m p) ?_ ?_ ?_ ?_ ?_ ⟨he, hGe, hEx⟩ (hw e hGe)
    · rintro p _ ⟨hp, hGp, N, hS, rfl⟩
      exact hhalf p N hp hGp hS
    · rintro p _ ⟨_, _, N, hS, rfl⟩
      have := hS.1
      omega
    · rintro p p' _ ⟨_, _, N, hS, rfl⟩ ⟨_, _, N', hS', hq'⟩
      have := hS.unique hS' hq'
      omega
    · rintro p ⟨hp, hGp, hEx⟩
      obtain ⟨N, hS, h2⟩ := exists_two_childAt hT hA hrec (hq' p hp)
      obtain ⟨t, ht, hS'⟩ := h2 (Or.inl hEx)
      exact ⟨p + N, p + t, by omega, ⟨hp, hGp, N, hS, rfl⟩, ⟨hp, hGp, t, hS', rfl⟩⟩
    · rintro p _ ⟨hp, hGp, hEx⟩ ⟨_, _, N, hS, rfl⟩
      exact ⟨by omega, hG p N hp hGp hS, hEx.child hT hA hS⟩
  · push Not at hE
    refine tsum_modulus_eq_top_of_binary_family
      (Child := fun p q' => q ≤ p ∧ G p ∧ ∃ N, ChildAt h m p N ∧ q' = p + N)
      (S := fun p => q ≤ p ∧ G p) ?_ ?_ ?_ ?_ ?_ ⟨le_rfl, hGq⟩ (hw q hGq)
    · rintro p _ ⟨hp, hGp, N, hS, rfl⟩
      exact hhalf p N hp hGp hS
    · rintro p _ ⟨_, _, N, hS, rfl⟩
      have := hS.1
      omega
    · rintro p p' _ ⟨_, _, N, hS, rfl⟩ ⟨_, _, N', hS', hq'⟩
      have := hS.unique hS' hq'
      omega
    · rintro p ⟨hp, hGp⟩
      obtain ⟨N, hS, h2⟩ := exists_two_childAt hT hA hrec (hq' p hp)
      obtain ⟨t, ht, hS'⟩ := h2 (Or.inr (hE _ (by omega) (hG p N hp hGp hS)))
      exact ⟨p + N, p + t, by omega, ⟨hp, hGp, N, hS, rfl⟩, ⟨hp, hGp, t, hS', rfl⟩⟩
    · rintro p _ ⟨hp, hGp⟩ ⟨_, _, N, hS, rfl⟩
      exact ⟨by omega, hG p N hp hGp hS⟩

end Tableau

end MLC.Quadratic
