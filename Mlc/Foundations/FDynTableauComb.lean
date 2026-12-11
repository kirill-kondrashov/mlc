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

end Tableau

end MLC.Quadratic
