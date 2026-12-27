import Mlc.Research.YoccozCount
import Mlc.Foundations.FDynTableauDyn

/-!
# The number of critical returns after the orbit leaves a periodic critical nest

Let `z_j = f_c^j(0)`, and let `P_n(x)` be the pieces of a puzzle. Suppose that `z_P` is in `P_{h-1}(0)` but not in `P_h(0)`: the critical orbit follows a nest of period `P` up to the depth `h`, and
then leaves it.

* **`not_mem_multiple`**: then `z_{sP}` is in `P_{h-(s-1)P-1}(0)` and not in `P_{h-(s-1)P}(0)`: the depths of the returns fall by `P` each time, exactly.
* **`critCount_le`**: so for a time `T ≥ h + P` the degree of `f^k` on the piece of depth `T = N + k` of the critical value is at most `2^b`, where `b = 2M + P + 2` and `M` is a depth that separates
  `0` from `z_r`, `0 < r < P`; it does not depend on `h`. After the time `h + P` the pieces of depth `M` on the orbit must not contain `0` before `T - M`.

This is the count for the separating rings of `docs/plans/archive/separating_rings.md`, for a puzzle whose critical pieces do not touch the graph.
-/

open Complex Set
open scoped Real

namespace MLC.Quadratic

variable {c : ℂ} (B : PuzzleBase c)

namespace PuzzleBase

lemma mem_piece_symm {n : ℕ} {x y : ℂ} (h : y ∈ B.piece n x) : x ∈ B.piece n y := by
  rw [B.piece_eq_of_mem h]
  exact B.mem_piece_self (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩)

lemma mem_piece_trans {n : ℕ} {x y z : ℂ} (h : y ∈ B.piece n x) (h' : z ∈ B.piece n y) : z ∈ B.piece n x := by
  rwa [B.piece_eq_of_mem h] at h'

lemma mem_piece_of_le {m n : ℕ} (hmn : m ≤ n) {x y : ℂ} (h : y ∈ B.piece n x) : y ∈ B.piece m x :=
  B.piece_anti hmn (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩) h

lemma mem_piece_iterate {n t : ℕ} {x y : ℂ} (h : y ∈ B.piece (n + t) x) : (fc c)^[t] y ∈ B.piece n ((fc c)^[t] x) := by
  have h1 := B.image_piece_iterate_le (Nat.le_add_left t n) (connectedComponentIn_nonempty_iff.1 ⟨y, h⟩)
  rw [Nat.add_sub_cancel] at h1
  rw [← h1]; exact mem_image_of_mem _ h

/-- A piece over the piece of the value. -/
lemma mem_or_neg_mem {n : ℕ} {x y : ℂ} (hx : x ∈ B.domain (n + 1)) (h : fc c y ∈ B.piece n (fc c x)) : y ∈ B.piece (n + 1) x ∨ -y ∈ B.piece (n + 1) x := by
  rw [← B.image_piece_succ hx] at h
  obtain ⟨w, hw, e⟩ := h
  rcases fc_eq_fc_iff.1 e with rfl | rfl
  · exact Or.inl hw
  · exact Or.inr hw

end PuzzleBase

open PuzzleBase

variable (h0 : ∀ n, (0 : ℂ) ∈ B.domain n)
  (hinj : ∀ n x, x ∈ B.domain (n + 1) → (0 : ℂ) ∉ B.piece (n + 1) x → InjOn (fc c) (B.piece (n + 1) x)) {P M : ℕ}

include h0 in
lemma orbit_mem_domain (j n : ℕ) : (fc c)^[j] 0 ∈ B.domain n := B.iterate_mem_domain (h0 (n + j))

include h0 hinj in
/-- **The return of a point of the critical piece is as deep as the point**: if `a` is in `P_{e+P}(0)`, and `f^P(a)` is in `P_{e+1}(0)`, then `a` is in `P_{e+1+P}(0)`. -/
theorem mem_piece_of_return (hP : 1 ≤ P) (hr : ∀ r, 0 < r → r < P → (fc c)^[r] 0 ∉ B.piece M 0) {e : ℕ} (he : M ≤ e) (hPe : (fc c)^[P] 0 ∈ B.piece (e + 1) 0) {a : ℂ} (ha : a ∈ B.piece (e + P) 0)
    (hb : (fc c)^[P] a ∈ B.piece (e + 1) 0) : a ∈ B.piece (e + 1 + P) 0 := by
  have key : ∀ t l, l + t = P → 1 ≤ l → (fc c)^[l] a ∈ B.piece (e + 1 + t) ((fc c)^[l] 0) := by
    intro t
    induction t with
    | zero =>
      intro l hl _
      obtain rfl : l = P := by omega
      exact B.mem_piece_trans (B.mem_piece_symm hPe) hb
    | succ t ih =>
      intro l hl hl1
      have h1 := ih (l + 1) (by omega) (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h1
      rcases B.mem_or_neg_mem (orbit_mem_domain B h0 l _) h1 with h2 | h2
      · exact h2
      · exfalso
        have h3 : -(fc c)^[l] a ∈ B.piece (e + t + 1) ((fc c)^[l] 0) := B.mem_piece_of_le (by omega) h2
        have h4 : (fc c)^[l] a ∈ B.piece (e + t + 1) ((fc c)^[l] 0) := B.mem_piece_iterate (B.mem_piece_of_le (by omega) ha)
        have h5 : (0 : ℂ) ∈ B.piece (e + t + 1) ((fc c)^[l] 0) := by
          by_contra hn
          have h6 := hinj _ _ (orbit_mem_domain B h0 l _) hn h4 h3 (by rw [fc_neg])
          have h7 : (fc c)^[l] a = 0 := self_eq_neg.1 h6
          exact hn (h7 ▸ h4)
        exact hr l hl1 (by omega) (B.mem_piece_symm (B.mem_piece_of_le (by omega) h5))
  obtain ⟨p, rfl⟩ : ∃ p, P = p + 1 := ⟨P - 1, by omega⟩
  have h1 := key p 1 (by omega) le_rfl
  have h1 : fc c a ∈ B.piece (e + 1 + p) c := by simpa [fc_eq] using h1
  have ha' : a ∈ B.domain (e + 1 + p + 1) := by
    have : fc c a ∈ B.domain (e + 1 + p) := B.piece_subset_domain _ _ h1
    rw [B.domain_succ]; exact this
  have h2 := B.mem_piece_symm (zero_mem_piece B ha' (B.mem_piece_symm h1))
  rwa [show e + 1 + (p + 1) = e + 1 + p + 1 by omega]

include h0 hinj in
/-- **The depths of the returns.** If `z_P ∈ P_{h-1}(0) ∖ P_h(0)`, then `z_{(s+1)P} ∈ P_{h-sP-1}(0) ∖ P_{h-sP}(0)`, as long as this depth is large. -/
theorem not_mem_multiple (hP : 1 ≤ P) (hr : ∀ r, 0 < r → r < P → (fc c)^[r] 0 ∉ B.piece M 0) : ∀ (s d : ℕ), M ≤ d → (fc c)^[P] 0 ∈ B.piece (d + s * P) 0 →
    (fc c)^[P] 0 ∉ B.piece (d + s * P + 1) 0 → (fc c)^[(s + 1) * P] 0 ∈ B.piece d 0 ∧ (fc c)^[(s + 1) * P] 0 ∉ B.piece (d + 1) 0 := by
  intro s
  induction s with
  | zero =>
    intro d _ h1 h2
    simp only [zero_mul, add_zero, zero_add, one_mul] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  | succ s ih =>
    intro d hd h1 h2
    have e1 : d + (s + 1) * P = d + P + s * P := by ring
    obtain ⟨h3, h4⟩ := ih (d + P) (by omega) (by rwa [← e1]) (by rwa [← e1])
    have e2 : (fc c)^[(s + 1 + 1) * P] 0 = (fc c)^[P] ((fc c)^[(s + 1) * P] 0) := by rw [← Function.iterate_add_apply]; congr 1; ring
    rw [e2]
    refine ⟨B.mem_piece_trans (B.mem_piece_of_le (by omega) h1) (B.mem_piece_iterate h3), fun h5 => h4 ?_⟩
    have hPe : (fc c)^[P] 0 ∈ B.piece (d + 1) 0 := B.mem_piece_of_le (by nlinarith) h1
    have := mem_piece_of_return B h0 hinj hP hr hd hPe h3 h5
    rwa [show d + P + 1 = d + 1 + P by omega]

include h0 hinj in
/-- **No critical return before the orbit leaves the nest**, seen from a later time `T`: `z_q ∉ P_{T-q+1}(0)` for `0 < q`, `q + M ≤ h`. -/
theorem not_mem_of_early (hP : 1 ≤ P) (hr : ∀ r, 0 < r → r < P → (fc c)^[r] 0 ∉ B.piece M 0) {h : ℕ} (h1 : (fc c)^[P] 0 ∈ B.piece h 0) (h2 : (fc c)^[P] 0 ∉ B.piece (h + 1) 0) {q n : ℕ} (hq : 0 < q)
    (hqh : q + M ≤ h) (hn : h + P ≤ q + n) (hnM : M ≤ n) : (fc c)^[q] 0 ∉ B.piece (n + 1) 0 := by
  intro hmem
  obtain ⟨s, r, hr1, rfl⟩ : ∃ s r, r < P ∧ q = s * P + r := ⟨q / P, q % P, Nat.mod_lt _ (by omega), (Nat.div_add_mod' q P).symm⟩
  cases s with
  | zero =>
    rw [zero_mul, zero_add] at hmem hq
    exact hr r hq hr1 (B.mem_piece_of_le (by omega) hmem)
  | succ s =>
    -- the depth of `z_{(s+1)P}`
    have hs : s * P ≤ h := by nlinarith
    have hd : h - s * P + s * P = h := Nat.sub_add_cancel hs
    have hdM : M + r + P ≤ h - s * P := by
      have : (s + 1) * P = s * P + P := by ring
      omega
    obtain ⟨h3, h4⟩ := not_mem_multiple B h0 hinj hP hr s (h - s * P) (by omega) (by rwa [hd]) (by rwa [hd])
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · rw [add_zero] at hmem hn
      refine h4 (B.mem_piece_of_le ?_ hmem)
      have : (s + 1) * P = s * P + P := by ring
      omega
    · have h5 : (fc c)^[r] ((fc c)^[(s + 1) * P] 0) ∈ B.piece M ((fc c)^[r] 0) := B.mem_piece_iterate (B.mem_piece_of_le (by omega) h3)
      rw [← Function.iterate_add_apply, add_comm r] at h5
      exact hr r hr0 hr1 (B.mem_piece_trans (B.mem_piece_of_le (by omega) hmem) (B.mem_piece_symm h5))

include h0 hinj in
/-- **The number of critical returns is bounded independently of the depth `h`** at which the orbit leaves the nest. The hypothesis `hlate`: between the times `h + P` and `N + k - M` the pieces of depth `M`
on the orbit do not contain `0`. -/
theorem critCount_le (hP : 1 ≤ P) (hr : ∀ r, 0 < r → r < P → (fc c)^[r] 0 ∉ B.piece M 0) {h N k : ℕ} (h1 : (fc c)^[P] 0 ∈ B.piece h 0) (h2 : (fc c)^[P] 0 ∉ B.piece (h + 1) 0) (hT : h + P ≤ N + k)
    (hlate : ∀ q, h + P < q → q + M ≤ N + k → (fc c)^[q] 0 ∉ B.piece M 0) : critCount B N k c ≤ 2 * M + P + 2 := by
  classical
  set S : Finset ℕ := (Finset.range k).filter fun i => (0 : ℂ) ∈ B.piece (N + k - i) ((fc c)^[i] c) with hS
  have hcount : critCount B N k c = S.card := by
    unfold critCount
    rw [hS, Finset.card_filter]
  have hsub : S ⊆ Finset.Ico (h - M) (h + P + 1) ∪ Finset.Ico (N + k - M) (N + k) := by
    intro i hi
    rw [hS, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hik, hi0⟩ := hi
    have e : (fc c)^[i] c = (fc c)^[i + 1] 0 := by rw [Function.iterate_succ_apply]; simp [fc_eq]
    rw [e] at hi0
    have hi0 := B.mem_piece_symm hi0
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
    by_contra hcon
    rw [not_or, not_and_or, not_and_or] at hcon
    obtain ⟨a1, a2⟩ := hcon
    have a3 : i < N + k - M := by omega
    rcases a1 with a1 | a1
    · refine not_mem_of_early B h0 hinj hP hr h1 h2 (q := i + 1) (n := N + k - i - 1) (by omega) (by omega) (by omega) (by omega) ?_
      rwa [show N + k - i - 1 + 1 = N + k - i by omega]
    · exact hlate (i + 1) (by omega) (by omega) (B.mem_piece_of_le (by omega) hi0)
  rw [hcount]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Nat.card_Ico, Nat.card_Ico]
  omega

end MLC.Quadratic
