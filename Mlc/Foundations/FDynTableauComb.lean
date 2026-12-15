import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Set
import Mathlib.Tactic.Push
import Mlc.Foundations.FDynPuzzleTree

/-!
# The combinatorics of the tableau of the critical orbit: the two children of an excellent annulus

Write `h j` for the number of depths `d` with `z_j = f^j(0) ∈ P_d(0)` (the *semi-critical depth*
of the column `j`; `z_j ∈ P_d(0) ⟺ d < h j`). Two facts of the dynamics (the seventeenth brick)
are all that the combinatorics of Branner, Hubbard and Yoccoz needs:

* `RuleT h` (the rule of the tableau, `puzzle_tableau_rule`): if `z_i ∈ P_s(0)` and `t ≤ s`, then
  `z_{i+t} ∈ P_{s-t}(0)` exactly when `z_t ∈ P_{s-t}(0)`;
* `RuleA h` (the preimage of a child, `puzzle_child_preimage`): if the orbit is back in `P_{q+1}(0)`
  at time `N` and stays out of `P_{q+N-i}(0)` at the times `0 < i < N`, then `z_m ∈ P_{q+N}(0)` and
  `z_{m+N} ∈ P_{q+1}(0)` give `z_m ∈ P_{q+N+1}(0)`.

A *strict child* of the depth `p` at the return time `N` is the depth `p + N`: `z_N ∈ P_{p+1}(0)` and
`z_i ∉ P_{p+N-1-i}(0)` for `0 < i < N` (`Strict`, the hypotheses of `puzzle_ring_modulus_child`).
The depth `p` is *excellent* when no `z_j` has semi-critical depth `p` or `p + 1`, i.e. when the
double annulus `P_{p-1}(0) ∖ P_{p+1}(0)` contains no point of the critical orbit. The first return
time `k` to `P_{p+1}(0)` is a strict child. The columns `k + t`, `1 ≤ t ≤ h k - p`, in the shadow of
the first return then follow a *chain*: the returns among them are the multiples of `k`, and their
reach `j + h j` does not exceed that of `k`. The first return after the shadow is a second strict
child (`tableau_two_children`).
-/

namespace MLC.Quadratic

namespace Tableau

/-- The rule of the tableau of the critical orbit. -/
def RuleT (h : ℕ → ℕ) : Prop :=
  ∀ i t s : ℕ, 1 ≤ i → 1 ≤ t → t ≤ s → s < h i → (s - t < h (i + t) ↔ s - t < h t)

/-- The preimage of a child under `f^N`: the third rule of the tableau. -/
def RuleA (h : ℕ → ℕ) : Prop :=
  ∀ q N m : ℕ, 1 ≤ N → 1 ≤ m → q + 2 ≤ h N → (∀ i, 0 < i → i < N → h i + i ≤ q + N) →
    q + N + 1 ≤ h m → q + 2 ≤ h (m + N) → q + N + 2 ≤ h m

/-- The depth `p + N` is a strict child of the depth `p`. -/
def Strict (h : ℕ → ℕ) (p N : ℕ) : Prop :=
  1 ≤ N ∧ p + 2 ≤ h N ∧ ∀ i, 0 < i → i < N → h i + i + 1 ≤ p + N

/-- An *excellent* depth: no column has semi-critical depth `p` or `p + 1`. -/
def Excellent (h : ℕ → ℕ) (p : ℕ) : Prop :=
  ∀ j, 1 ≤ j → h j ≠ p ∧ h j ≠ p + 1

/-- **The chain in the shadow of the first return.** Let `k` be the first return to `P_{p+1}(0)`
and `H = h k`, and let `p` be excellent. For `1 ≤ t ≤ H - p`, the column `k + t` has reach at most
that of `k`, and a return `t` among these columns has `k ≤ t` and `h t + t = H + k` (the heights of
the chain decrease by `k` at each step). -/
theorem tableau_chain {h : ℕ → ℕ} (hT : RuleT h) (hA : RuleA h) {p k : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k)
    (hH : p + 2 ≤ h k) (hfirst : ∀ i, 0 < i → i < k → h i ≤ p + 1)
    (hEx : ∀ j, 1 ≤ j → h j ≠ p ∧ h j ≠ p + 1) :
    ∀ t, 1 ≤ t → t + p ≤ h k →
      h (k + t) + t ≤ h k ∧ (p + 2 ≤ h t → k ≤ t ∧ h t + t = h k + k) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht1 htp
    -- the returns in the chain
    have hii : p + 2 ≤ h t → k ≤ t ∧ h t + t = h k + k := by
      intro hht
      have hkt : k ≤ t := by
        by_contra hlt
        have := hfirst t ht1 (by omega)
        omega
      refine ⟨hkt, ?_⟩
      rcases Nat.eq_or_lt_of_le hkt with hEq | hlt
      · subst hEq; rfl
      · -- `t = k + t'` with `t' < t`
        obtain ⟨t', rfl⟩ : ∃ t', t = k + t' := ⟨t - k, by omega⟩
        have ht'1 : 1 ≤ t' := by omega
        have ht'lt : t' < k + t' := by omega
        obtain ⟨hi', hii'⟩ := ih t' ht'lt ht'1 (by omega)
        -- `h t ≤ H - t'`
        have hle : h (k + t') + t' ≤ h k := hi'
        -- `h t ≤ h t'`
        have h1 : h (k + t') ≤ h t' := by
          have := (hT k t' (t' + (h (k + t') - 1)) hk ht'1 (by omega) (by omega)).1
          have h2 : t' + (h (k + t') - 1) - t' < h (k + t') := by omega
          have := this h2
          omega
        have hht' : p + 2 ≤ h t' := by omega
        obtain ⟨_, hh'⟩ := hii' hht'
        -- equality `h t + t' = H`
        have h3 : h (k + t') + t' = h k := by
          by_contra hne
          have hlt2 : h (k + t') + t' < h k := by omega
          have key := hT k t' (t' + h (k + t')) hk ht'1 (by omega) (by omega)
          have hfalse : ¬ (t' + h (k + t') - t' < h (k + t')) := by omega
          have h5 : ¬ (t' + h (k + t') - t' < h t') := fun hh => hfalse (key.2 hh)
          omega
        omega
    refine ⟨?_, hii⟩
    -- the reach of the column `k + t`
    by_contra hbig
    have hbig' : h k < h (k + t) + t := by omega
    have hth : h k - t ≤ h t := by
      have := (hT k t (h k - 1) hk ht1 (by omega) (by omega)).1
      have h2 : h k - 1 - t < h (k + t) := by omega
      have := this h2
      omega
    have hpt : p + 2 ≤ h t := by
      have h1 := (hEx t ht1).1
      have h2 := (hEx t ht1).2
      omega
    obtain ⟨hkt, hheq⟩ := hii hpt
    have := hA (h k - t - 1) k t hk ht1 (by omega)
      (by
        intro i hi0 hik
        have h1 := hfirst i hi0 hik
        have h2 := (hEx i hi0).1
        have h3 := (hEx i hi0).2
        omega)
      (by omega) (by rw [Nat.add_comm t k]; omega)
    omega

/-- **An excellent depth has two strict children** (stage S5). If the critical orbit is recurrent
(`h` unbounded) and the tableau obeys the two rules, then a depth `p ≥ 1` with no column of
semi-critical depth `p` or `p + 1` has two different strict children: the first return `k` to
`P_{p+1}(0)`, and the first return after the shadow `[k, k + h k - p]` of `k`. -/
theorem tableau_two_children {h : ℕ → ℕ} (hT : RuleT h) (hA : RuleA h)
    (hrec : ∀ B X : ℕ, ∃ j, X ≤ j ∧ B ≤ h j) {p : ℕ} (hp : 1 ≤ p)
    (hEx : ∀ j, 1 ≤ j → h j ≠ p ∧ h j ≠ p + 1) :
    ∃ N₁ N₂, N₁ ≠ N₂ ∧ Strict h p N₁ ∧ Strict h p N₂ := by
  classical
  -- the first return
  have hkex : ∃ j, 1 ≤ j ∧ p + 2 ≤ h j := by
    obtain ⟨j, hj, hjh⟩ := hrec (p + 2) 1
    exact ⟨j, hj, hjh⟩
  obtain ⟨k, ⟨hk1, hkH⟩, hkmin⟩ : ∃ k, (1 ≤ k ∧ p + 2 ≤ h k) ∧
      ∀ i, i < k → ¬ (1 ≤ i ∧ p + 2 ≤ h i) :=
    ⟨Nat.find hkex, Nat.find_spec hkex, fun i hi => Nat.find_min hkex hi⟩
  have hfirst : ∀ i, 0 < i → i < k → h i ≤ p + 1 := by
    intro i hi0 hik
    have := hkmin i hik
    omega
  have hsmall : ∀ i, 0 < i → i < k → h i + 1 ≤ p := by
    intro i hi0 hik
    have h1 := hfirst i hi0 hik
    have h2 := (hEx i hi0).1
    have h3 := (hEx i hi0).2
    omega
  -- the second return, after the shadow
  have hNex : ∃ j, (k + (h k - p) + 1) ≤ j ∧ p + 2 ≤ h j := hrec (p + 2) (k + (h k - p) + 1)
  obtain ⟨N, ⟨hNX, hNH⟩, hNmin⟩ : ∃ N, (k + (h k - p) + 1 ≤ N ∧ p + 2 ≤ h N) ∧
      ∀ i, i < N → ¬ (k + (h k - p) + 1 ≤ i ∧ p + 2 ≤ h i) :=
    ⟨Nat.find hNex, Nat.find_spec hNex, fun i hi => Nat.find_min hNex hi⟩
  refine ⟨k, N, by omega, ⟨hk1, hkH, ?_⟩, ⟨by omega, hNH, ?_⟩⟩
  · intro i hi0 hik
    have := hsmall i hi0 hik
    omega
  · intro i hi0 hiN
    by_cases hik : i < k
    · have := hsmall i hi0 hik
      omega
    by_cases hiX : i < k + (h k - p) + 1
    · rcases Nat.eq_or_lt_of_le (not_lt.1 hik) with hEq | hlt
      · subst hEq; omega
      · obtain ⟨t, rfl⟩ : ∃ t, i = k + t := ⟨i - k, by omega⟩
        have := (tableau_chain hT hA hp hk1 hkH hfirst hEx t (by omega) (by omega)).1
        omega
    · have h1 := hNmin i hiN
      have h2 : h i ≤ p + 1 := by
        by_contra hc
        exact h1 ⟨by omega, by omega⟩
      have h3 := (hEx i hi0).1
      have h4 := (hEx i hi0).2
      omega

/-- **The first return to `P_{p+1}(0)` is a strict child** once `p` exceeds the semi-critical depth
of the critical value (`p > h 1`): a return `N` preceded by a column of semi-critical depth `p + 1`
would give `z_1 ∈ P_p(0)` by the rule of the tableau. -/
theorem tableau_first_return_strict {h : ℕ → ℕ} (hT : RuleT h) {p N : ℕ} (hp : h 1 < p)
    (hN : 1 ≤ N) (hNH : p + 2 ≤ h N) (hfirst : ∀ i, 0 < i → i < N → h i ≤ p + 1) :
    Strict h p N := by
  refine ⟨hN, hNH, fun i hi0 hiN => ?_⟩
  by_cases hi : i + 1 < N
  · have := hfirst i hi0 hiN
    omega
  · have hiN' : i + 1 = N := by omega
    have h1 := hfirst i hi0 hiN
    by_contra hbad
    have h2 : h i = p + 1 := by omega
    have key := hT i 1 p hi0 le_rfl (by omega) (by omega)
    rw [hiN'] at key
    have := key.1 (by omega)
    omega

/-- **A depth is the strict child of at most one depth.** -/
theorem Strict.unique {h : ℕ → ℕ} {p₁ p₂ N₁ N₂ : ℕ} (h₁ : Strict h p₁ N₁) (h₂ : Strict h p₂ N₂)
    (hsum : p₁ + N₁ = p₂ + N₂) : N₁ = N₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := h₂.2.2 N₁ h₁.1 hlt
    have := h₁.2.1
    omega
  · have := h₁.2.2 N₂ h₂.1 hlt
    have := h₂.2.1
    omega

/-- **The strict child of an excellent depth is excellent** (the third rule of the tableau, for the
columns of semi-critical depth `p + N` and `p + N + 1`). -/
theorem tableau_excellent_child {h : ℕ → ℕ} (hT : RuleT h) (hA : RuleA h) {p N : ℕ}
    (hp : 1 ≤ p) (hEx : Excellent h p) (hS : Strict h p N) : Excellent h (p + N) := by
  intro m hm
  obtain ⟨hN, hNH, hdiag⟩ := hS
  have hd : ∀ i, 0 < i → i < N → h i + i ≤ p + N := fun i h0 h1 => by
    have := hdiag i h0 h1
    omega
  have hd' : ∀ i, 0 < i → i < N → h i + i ≤ (p - 1) + N := fun i h0 h1 => by
    have := hdiag i h0 h1
    omega
  constructor
  · intro hmN
    -- `h m = p + N`
    have h1 : p + N - 1 - N < h (m + N) :=
      (hT m N (p + N - 1) hm hN (by omega) (by omega)).2 (by omega)
    have h3 : ¬ (p - 1 + N + 2 ≤ h m) := by omega
    have h4 : ¬ (p - 1 + 2 ≤ h (m + N)) := fun hh =>
      h3 (hA (p - 1) N m hN hm (by omega) hd' (by omega) hh)
    have := (hEx (m + N) (by omega)).1
    omega
  · intro hmN
    -- `h m = p + N + 1`
    have h1 : p + N - N < h (m + N) :=
      (hT m N (p + N) hm hN (by omega) (by omega)).2 (by omega)
    have h3 : ¬ (p + N + 2 ≤ h m) := by omega
    have h4 : ¬ (p + 2 ≤ h (m + N)) := fun hh =>
      h3 (hA p N m hN hm hNH hd (by omega) hh)
    have := (hEx (m + N) (by omega)).2
    omega

open scoped ENNReal in
/-- **The sum of the moduli diverges** (stage S5, abstract form). Let `h` be the semi-critical depths
of a recurrent critical orbit obeying the two rules of the tableau, and `m p` the moduli of the
critical annuli, with `m p ≤ 2 · m (p + N)` for every strict child. If some excellent depth has
nonzero modulus, then `∑ m p = ∞`: the descendants of an excellent depth form a binary tree
(`tableau_two_children`, `tableau_excellent_child`), counted by `tsum_modulus_eq_top_of_binary_family`. -/
theorem tableau_tsum_modulus_top {h : ℕ → ℕ} (hT : RuleT h) (hA : RuleA h)
    (hrec : ∀ B X : ℕ, ∃ j, X ≤ j ∧ B ≤ h j) {m : ℕ → ℝ≥0∞}
    (hhalf : ∀ p N, 1 ≤ p → Strict h p N → m p ≤ 2 * m (p + N)) {e : ℕ} (he1 : 1 ≤ e)
    (hEx : Excellent h e) (hm : m e ≠ 0) : ∑' d, m d = ⊤ := by
  refine tsum_modulus_eq_top_of_binary_family
    (Child := fun p q => 1 ≤ p ∧ ∃ N, Strict h p N ∧ q = p + N)
    (S := fun q => 1 ≤ q ∧ Excellent h q) ?_ ?_ ?_ ?_ ?_ ⟨he1, hEx⟩ hm
  · rintro p q ⟨hp, N, hS, rfl⟩
    exact hhalf p N hp hS
  · rintro p q ⟨hp, N, hS, rfl⟩
    have := hS.1
    omega
  · rintro p p' q ⟨hp, N, hS, rfl⟩ ⟨hp', N', hS', hq⟩
    have := hS.unique hS' hq
    omega
  · rintro p ⟨hp, hEx⟩
    obtain ⟨N₁, N₂, hne, hS₁, hS₂⟩ := tableau_two_children hT hA hrec hp hEx
    exact ⟨p + N₁, p + N₂, by omega, ⟨hp, N₁, hS₁, rfl⟩, ⟨hp, N₂, hS₂, rfl⟩⟩
  · rintro p q ⟨hp, hEx⟩ ⟨_, N, hS, rfl⟩
    exact ⟨by omega, tableau_excellent_child hT hA hp hEx hS⟩

/-- **The shift of the semi-critical depth by a strict child.** Let `k` be a strict child of `p`
(`Strict h p k`). A column `m` of semi-critical depth in `[p + k, h k + k - 1]` is carried by the
return `k` to the column `m + k` of semi-critical depth `h m - k`: the rule of the tableau gives the
lower bound, and the preimage of a child the upper bound. -/
theorem tableau_shift {h : ℕ → ℕ} (hT : RuleT h) (hA : RuleA h) {p k : ℕ} (hp : 1 ≤ p)
    (hS : Strict h p k) {m : ℕ} (hm : 1 ≤ m) (h1 : p + k ≤ h m) (h2 : h m + 1 ≤ h k + k) :
    h (m + k) + k = h m := by
  obtain ⟨hk, hkH, hdiag⟩ := hS
  have hlow : h m - k ≤ h (m + k) := by
    have key := (hT m k (h m - 1) hm hk (by omega) (by omega)).2 (by omega)
    omega
  have hup : h (m + k) ≤ h m - k := by
    by_contra hbig
    have := hA (h m - k - 1) k m hk hm (by omega)
      (fun i hi0 hik => by
        have := hdiag i hi0 hik
        omega)
      (by omega) (by omega)
    omega
  omega

/-- **A return is never preceded by a column of semi-critical depth `p + 1`** when `p` exceeds the
semi-critical depth of the critical value. -/
theorem tableau_no_pred {h : ℕ → ℕ} (hT : RuleT h) {p i : ℕ} (hp : h 1 < p) (hi : 1 ≤ i)
    (hN : p + 2 ≤ h (i + 1)) : h i ≠ p + 1 := by
  intro heq
  have key := hT i 1 p hi le_rfl (by omega) (by omega)
  have := key.1 (by omega)
  omega

/-- **A non-excellent child forces a second child** (Milnor's `(d)`, stage S5). Let `k` be the first
return to `P_{p+1}(0)`, a strict child of `p > h 1`, and suppose that the child `q = p + k` is not
excellent: some column has semi-critical depth `q` or `q + 1`, the first one being `w`. Then the first
return after the column `w + k` (where, by `tableau_shift`, the semi-critical depth is `p` or
`p + 1`) is a second strict child of `p`. -/
theorem tableau_second_child_of_witness {h : ℕ → ℕ} (hT : RuleT h) (hA : RuleA h)
    (hrec : ∀ B X : ℕ, ∃ j, X ≤ j ∧ B ≤ h j) {p k : ℕ} (hp : h 1 < p) (hS : Strict h p k)
    (hfirst : ∀ i, 0 < i → i < k → h i ≤ p + 1)
    (hw : ∃ w, 1 ≤ w ∧ (h w = p + k ∨ h w = p + k + 1)) :
    ∃ N, N ≠ k ∧ Strict h p N := by
  classical
  obtain ⟨w, ⟨hw1, hwv⟩, hwmin⟩ : ∃ w, (1 ≤ w ∧ (h w = p + k ∨ h w = p + k + 1)) ∧
      ∀ t, t < w → ¬ (1 ≤ t ∧ (h t = p + k ∨ h t = p + k + 1)) :=
    ⟨Nat.find hw, Nat.find_spec hw, fun t ht => Nat.find_min hw ht⟩
  obtain ⟨hk1, hkH, hdiag⟩ := hS
  have hshift : h (w + k) + k = h w :=
    tableau_shift hT hA (by omega) ⟨hk1, hkH, hdiag⟩ hw1 (by omega) (by omega)
  obtain ⟨N, hNX, hNH, hNmin⟩ : ∃ N, w + k ≤ N ∧ p + 2 ≤ h N ∧
      ∀ i, i < N → ¬ (w + k ≤ i ∧ p + 2 ≤ h i) := by
    have hex : ∃ j, w + k ≤ j ∧ p + 2 ≤ h j := hrec (p + 2) (w + k)
    exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
      fun i hi => Nat.find_min hex hi⟩
  have hNne : N ≠ w + k := by
    intro hEq
    subst hEq
    omega
  have hNne1 : h w = p + k + 1 → N ≠ w + k + 1 := by
    intro hwq hEq
    have := tableau_no_pred hT hp (by omega : 1 ≤ w + k) (by rw [← hEq]; exact hNH)
    omega
  refine ⟨N, by omega, by omega, hNH, fun i hi0 hiN => ?_⟩
  by_cases hret : p + 2 ≤ h i
  · -- a return before `N` lies before `w + k`
    have hiw2 : i < w + k := by
      by_contra hge
      exact hNmin i hiN ⟨by omega, hret⟩
    rcases lt_trichotomy i w with hlt | heq | hgt
    · -- `i < w`
      obtain ⟨t, rfl⟩ : ∃ t, w = i + t := ⟨w - i, by omega⟩
      have ht1 : 1 ≤ t := by omega
      by_cases hts : h i ≤ t
      · omega
      · have hmin' := hwmin t (by omega)
        -- the reach of `i` is at most `w + q + 1`
        have hA1 : h i ≤ t + (p + k) + 1 := by
          by_contra hbig
          have e1 : ¬ (p + k + 1 < h t) := fun hh => by
            have := (hT i t (p + k + 1 + t) hi0 ht1 (by omega) (by omega)).2 (by omega)
            omega
          have e2 := (hT i t (t + h (i + t) - 1) hi0 ht1 (by omega) (by omega)).1 (by omega)
          exact hmin' ⟨ht1, by omega⟩
        by_cases hc1 : h i + 1 ≤ t + (p + k)
        · omega
        by_cases hc2 : h i = t + (p + k)
        · omega
        · have hc3 : h i = t + (p + k) + 1 := by omega
          rcases hwv with hwq | hwq
          · -- `h w = q`: impossible
            have e3 : ¬ (p + k < h t) := fun hh => by
              have := (hT i t (t + p + k) hi0 ht1 (by omega) (by omega)).2 (by omega)
              omega
            have e4 := (hT i t (t + p + k - 1) hi0 ht1 (by omega) (by omega)).1 (by omega)
            exact absurd (hmin' ⟨ht1, by omega⟩) (by simp)
          · have := hNne1 hwq
            omega
    · subst heq
      rcases hwv with hwq | hwq
      · omega
      · have := hNne1 hwq
        omega
    · -- `w < i < w + k`: not a return
      obtain ⟨s, rfl⟩ : ∃ s, i = w + s := ⟨i - w, by omega⟩
      have hs1 : 1 ≤ s := by omega
      have hsk : h s ≤ p + 1 := hfirst s (by omega) (by omega)
      by_cases hc : p + 1 + s < h w
      · have h2 := hT w s (p + 1 + s) hw1 hs1 (by omega) hc
        have := h2.1 (by omega)
        omega
      · have hsk' : s + 1 = k := by omega
        have h2 := hT w s (p + s) hw1 hs1 (by omega) (by omega)
        have h3 := h2.1 (by omega)
        have h4 := tableau_no_pred hT hp hs1 (by rw [hsk']; exact hkH)
        omega
  · have h1 : h i ≤ p + 1 := by omega
    by_cases hi2 : i + 2 ≤ N
    · omega
    · have hiN' : i + 1 = N := by omega
      have := tableau_no_pred hT hp hi0 (by rw [hiN']; exact hNH)
      omega

/-- **Every depth above `h 1` is branching or has an excellent only child** (Milnor's `(d)`): the first
return `k` to `P_{p+1}(0)` is a strict child of `p`; either the child `p + k` is excellent, or a
second strict child exists. -/
theorem tableau_two_children_or_excellent {h : ℕ → ℕ} (hT : RuleT h) (hA : RuleA h)
    (hrec : ∀ B X : ℕ, ∃ j, X ≤ j ∧ B ≤ h j) {p : ℕ} (hp : h 1 < p) :
    ∃ k, Strict h p k ∧ ((1 ≤ p + k ∧ Excellent h (p + k)) ∨ ∃ N, N ≠ k ∧ Strict h p N) := by
  classical
  have hex : ∃ j, 1 ≤ j ∧ p + 2 ≤ h j := by
    obtain ⟨j, hj, hjh⟩ := hrec (p + 2) 1
    exact ⟨j, hj, hjh⟩
  obtain ⟨k, ⟨hk1, hkH⟩, hkmin⟩ : ∃ k, (1 ≤ k ∧ p + 2 ≤ h k) ∧
      ∀ t, t < k → ¬ (1 ≤ t ∧ p + 2 ≤ h t) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩
  have hS : Strict h p k :=
    tableau_first_return_strict hT hp hk1 hkH (fun i hi0 hik => by
      by_contra hc
      exact hkmin i hik ⟨hi0, by omega⟩)
  refine ⟨k, hS, ?_⟩
  by_cases hEx : Excellent h (p + k)
  · exact Or.inl ⟨by omega, hEx⟩
  · right
    have hw : ∃ w, 1 ≤ w ∧ (h w = p + k ∨ h w = p + k + 1) := by
      by_contra hno
      push_neg at hno
      exact hEx fun j hj => ⟨fun h' => (hno j hj).1 h', fun h' => (hno j hj).2 h'⟩
    exact tableau_second_child_of_witness hT hA hrec hp hS
      (fun i hi0 hik => by
        by_contra hc
        exact hkmin i hik ⟨hi0, by omega⟩) hw

open scoped ENNReal in
/-- **The divergence of the moduli from a depth `L` on** (Milnor's `(d)` absorbed into the counting).
A recurrent tableau obeying the two rules, with the moduli nonzero from the depth `L` on and every
strict child of a depth `p ≥ L` having at least half the modulus of its parent, has `∑ m d = ∞`.
The rings of depths below `L` are not used: the tree of descendants lives above `L`. -/
theorem tableau_tsum_modulus_top_from {h : ℕ → ℕ} (hT : RuleT h) (hA : RuleA h)
    (hrec : ∀ B X : ℕ, ∃ j, X ≤ j ∧ B ≤ h j) {m : ℕ → ℝ≥0∞} (L : ℕ)
    (hhalf : ∀ p N, L ≤ p → 1 ≤ p → Strict h p N → m p ≤ 2 * m (p + N))
    (hm : ∀ d, L ≤ d → m d ≠ 0) : ∑' d, m d = ⊤ := by
  by_cases hE : ∃ e, L ≤ e ∧ 1 ≤ e ∧ Excellent h e
  · obtain ⟨e, heL, he1, hEx⟩ := hE
    refine tsum_modulus_eq_top_of_binary_family
      (Child := fun p q => L ≤ p ∧ 1 ≤ p ∧ ∃ N, Strict h p N ∧ q = p + N)
      (S := fun q => L ≤ q ∧ 1 ≤ q ∧ Excellent h q) ?_ ?_ ?_ ?_ ?_ ⟨heL, he1, hEx⟩ (hm e heL)
    · rintro p q ⟨hpL, hp, N, hS, rfl⟩
      exact hhalf p N hpL hp hS
    · rintro p q ⟨hpL, hp, N, hS, rfl⟩
      have := hS.1
      omega
    · rintro p p' q ⟨_, hp, N, hS, rfl⟩ ⟨_, hp', N', hS', hq⟩
      have := hS.unique hS' hq
      omega
    · rintro p ⟨hpL, hp, hEx⟩
      obtain ⟨N₁, N₂, hne, hS₁, hS₂⟩ := tableau_two_children hT hA hrec hp hEx
      exact ⟨p + N₁, p + N₂, by omega, ⟨hpL, hp, N₁, hS₁, rfl⟩, ⟨hpL, hp, N₂, hS₂, rfl⟩⟩
    · rintro p q ⟨hpL, hp, hEx⟩ ⟨_, _, N, hS, rfl⟩
      have := hS.1
      exact ⟨by omega, by omega, tableau_excellent_child hT hA hp hEx hS⟩
  · push_neg at hE
    refine tsum_modulus_eq_top_of_binary_family
      (Child := fun p q => max L (h 1 + 1) ≤ p ∧ ∃ N, Strict h p N ∧ q = p + N)
      (S := fun q => max L (h 1 + 1) ≤ q) ?_ ?_ ?_ ?_ ?_ (le_refl (max L (h 1 + 1)))
      (hm _ (le_max_left _ _))
    · rintro p q ⟨hp, N, hS, rfl⟩
      exact hhalf p N (le_trans (le_max_left _ _) hp)
        (by have := le_trans (Nat.succ_le_succ (Nat.zero_le (h 1))) (le_trans (le_max_right _ _) hp)
            omega) hS
    · rintro p q ⟨hp, N, hS, rfl⟩
      have := hS.1
      omega
    · rintro p p' q ⟨_, N, hS, rfl⟩ ⟨_, N', hS', hq⟩
      have := hS.unique hS' hq
      omega
    · intro p hp
      have hp1 : h 1 < p := by have := le_trans (le_max_right _ _) hp; omega
      obtain ⟨k, hSk, hor⟩ := tableau_two_children_or_excellent hT hA hrec hp1
      have hk := hSk.1
      rcases hor with ⟨h1, hEx⟩ | ⟨N, hNk, hSN⟩
      · exact absurd hEx (hE _ (by have := le_trans (le_max_left _ _) hp; omega) h1)
      · exact ⟨p + k, p + N, by omega, ⟨hp, k, hSk, rfl⟩, ⟨hp, N, hSN, rfl⟩⟩
    · rintro p q hp ⟨_, N, hS, rfl⟩
      have := hS.1
      omega

open scoped ENNReal in
/-- **The divergence of the moduli over the tree of good depths** (Milnor's `(d)` with a hereditary
predicate). Let `G` be a predicate on depths inherited by strict children, with the moduli nonzero
at good depths and every strict child of a good depth having at least half the modulus of its
parent. If some depth `q > h 1` is good, then `∑ m d = ∞`. Only the good depths are used: in the
dynamical setting they are the depths whose rings are genuine annuli. -/
theorem tableau_tsum_modulus_top_good {h : ℕ → ℕ} (hT : RuleT h) (hA : RuleA h)
    (hrec : ∀ B X : ℕ, ∃ j, X ≤ j ∧ B ≤ h j) {m : ℕ → ℝ≥0∞} (G : ℕ → Prop)
    (hG : ∀ p N, 1 ≤ p → G p → Strict h p N → G (p + N))
    (hhalf : ∀ p N, 1 ≤ p → G p → Strict h p N → m p ≤ 2 * m (p + N))
    (hm : ∀ d, G d → m d ≠ 0) {q : ℕ} (hq : h 1 < q) (hGq : G q) : ∑' d, m d = ⊤ := by
  by_cases hE : ∃ e, 1 ≤ e ∧ G e ∧ Excellent h e
  · obtain ⟨e, he1, hGe, hEx⟩ := hE
    refine tsum_modulus_eq_top_of_binary_family
      (Child := fun p q => 1 ≤ p ∧ G p ∧ ∃ N, Strict h p N ∧ q = p + N)
      (S := fun q => 1 ≤ q ∧ G q ∧ Excellent h q) ?_ ?_ ?_ ?_ ?_ ⟨he1, hGe, hEx⟩ (hm e hGe)
    · rintro p q ⟨hp, hGp, N, hS, rfl⟩
      exact hhalf p N hp hGp hS
    · rintro p q ⟨_, _, N, hS, rfl⟩
      have := hS.1
      omega
    · rintro p p' q ⟨_, _, N, hS, rfl⟩ ⟨_, _, N', hS', hq⟩
      have := hS.unique hS' hq
      omega
    · rintro p ⟨hp, hGp, hEx⟩
      obtain ⟨N₁, N₂, hne, hS₁, hS₂⟩ := tableau_two_children hT hA hrec hp hEx
      exact ⟨p + N₁, p + N₂, by omega, ⟨hp, hGp, N₁, hS₁, rfl⟩, ⟨hp, hGp, N₂, hS₂, rfl⟩⟩
    · rintro p q ⟨hp, hGp, hEx⟩ ⟨_, _, N, hS, rfl⟩
      have := hS.1
      exact ⟨by omega, hG p N hp hGp hS, tableau_excellent_child hT hA hp hEx hS⟩
  · push_neg at hE
    refine tsum_modulus_eq_top_of_binary_family
      (Child := fun p q => h 1 < p ∧ G p ∧ ∃ N, Strict h p N ∧ q = p + N)
      (S := fun q => h 1 < q ∧ G q) ?_ ?_ ?_ ?_ ?_ ⟨hq, hGq⟩ (hm q hGq)
    · rintro p q ⟨hp, hGp, N, hS, rfl⟩
      exact hhalf p N (by omega) hGp hS
    · rintro p q ⟨_, _, N, hS, rfl⟩
      have := hS.1
      omega
    · rintro p p' q ⟨_, _, N, hS, rfl⟩ ⟨_, _, N', hS', hq⟩
      have := hS.unique hS' hq
      omega
    · rintro p ⟨hp, hGp⟩
      obtain ⟨k, hSk, hor⟩ := tableau_two_children_or_excellent hT hA hrec hp
      have hk := hSk.1
      rcases hor with ⟨h1, hEx⟩ | ⟨N, hNk, hSN⟩
      · exact absurd hEx (hE _ h1 (hG p k (by omega) hGp hSk))
      · exact ⟨p + k, p + N, by omega, ⟨hp, hGp, k, hSk, rfl⟩, ⟨hp, hGp, N, hSN, rfl⟩⟩
    · rintro p q ⟨hp, hGp⟩ ⟨_, _, N, hS, rfl⟩
      have := hS.1
      exact ⟨by omega, hG p N (by omega) hGp hS⟩

open scoped ENNReal in
/-- **The divergence of the moduli without any hypothesis on excellent depths** (Milnor's `(d)`
absorbed into the counting): a recurrent tableau obeying the two rules, with strict children
halving the modulus and every modulus nonzero, has `∑ m d = ∞`. -/
theorem tableau_tsum_modulus_top_of_rules {h : ℕ → ℕ} (hT : RuleT h) (hA : RuleA h)
    (hrec : ∀ B X : ℕ, ∃ j, X ≤ j ∧ B ≤ h j) {m : ℕ → ℝ≥0∞}
    (hhalf : ∀ p N, 1 ≤ p → Strict h p N → m p ≤ 2 * m (p + N)) (hm : ∀ d, m d ≠ 0) :
    ∑' d, m d = ⊤ :=
  tableau_tsum_modulus_top_from hT hA hrec 0 (fun p N _ hp hS => hhalf p N hp hS) (fun d _ => hm d)

end Tableau

end MLC.Quadratic
