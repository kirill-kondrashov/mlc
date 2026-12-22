import Mlc.Foundations.FGlueHubbard
/-!
# Real centres with kneading `L R^{p-2} C` and their Markov matrices (register entry R36)

Let `f_c(x) = x² + c` and `x_k = f_c^k(0)` (`orb c k`).

* **`exists_realCentre`**: for every `p ≥ 3` there is a real parameter `c ∈ (-2, -1]` with
  `x_p = 0` and `x_k > 0` for `2 ≤ k < p` (and `x_1 = c < 0`): a superattracting parameter of exact
  period `p` with kneading sequence `L R^{p-2} C`. (Proof: `c` is the infimum of the closed set of
  `c ∈ [-2, 0]` where some `x_k`, `2 ≤ k ≤ p`, is `≤ 0`; at `c = -2` all of them equal `2`.)
* **`orb_succ_lt`**: then `x_2 > x_3 > ⋯ > x_{p-1} > x_p = 0 > x_1 = c`; so the marked points of the
  interval `[c, c² + c]` in increasing order are `pt 0 = x_1`, `pt j = x_{p+1-j}` (`hubbardPt`),
  and `f_c` maps `pt j` to `pt (j-1)` for `j ≥ 1` and `pt 0` to `pt (p-1)`.
* **`markovMatrix_eq_chainMatrix`**: the transition matrix of the Markov partition of `[c, c² + c]`
  into the `p - 1` intervals `I_j = [pt j, pt (j+1)]` (`markovMatrix`: entry `(j, k)` is `1` iff
  `I_k ⊆ f_c(I_j)`; `f_c` is monotone on each `I_j` since `0` is a marked point, so this counts the
  coverings) is the chain matrix `chainMatrix (p - 1)` of `FGlueHubbard`.

**Reading.** For a real centre the Hubbard tree is the real segment `[c, c² + c]` (the regulated
hull of the critical orbit; Douady–Hubbard, Milnor, *Dynamics in one complex variable*, and the
kneading theory of Milnor–Thurston), with edges the intervals `I_j`. This identification of the
Hubbard tree with the segment is cited, not formalized; with it, `not_R36` refutes R36 on the
Hubbard matrices of these real centres.
-/

namespace MLC.Foundations.Glue

open Set

/-- The critical orbit `x_k = f_c^k(0)` of `f_c(x) = x² + c`. -/
def orb (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => orb c k ^ 2 + c

theorem orb_succ (c : ℝ) (k : ℕ) : orb c (k + 1) = orb c k ^ 2 + c := rfl

theorem orb_one (c : ℝ) : orb c 1 = c := by simp [orb]

theorem orb_two (c : ℝ) : orb c 2 = c ^ 2 + c := by simp [orb]

theorem continuous_orb : ∀ k, Continuous fun c => orb c k
  | 0 => continuous_const
  | k + 1 => ((continuous_orb k).pow 2).add continuous_id

theorem orb_neg_two : ∀ k, 2 ≤ k → orb (-2) k = 2 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [orb_two]; norm_num
  | succ k _ ih => rw [orb_succ, ih]; norm_num

/-- **Real centres with kneading `L R^{p-2} C`.** For `p ≥ 3` there is `c ∈ (-2, -1]` with
`f_c^p(0) = 0` and `f_c^k(0) > 0` for `2 ≤ k < p`. -/
theorem exists_realCentre {p : ℕ} (hp : 3 ≤ p) :
    ∃ c : ℝ, -2 < c ∧ c ≤ -1 ∧ orb c p = 0 ∧ ∀ j, 2 ≤ j → j < p → 0 < orb c j := by
  set S : Set ℝ := Icc (-2) 0 ∩ ⋃ k ∈ Finset.Icc 2 p, {c | orb c k ≤ 0} with hS
  have hSc : IsClosed S := isClosed_Icc.inter
    (isClosed_biUnion_finset fun k _ => isClosed_le (continuous_orb k) continuous_const)
  have hm1 : (-1 : ℝ) ∈ S := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨2, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, by rw [orb_two]; norm_num⟩
  have hbdd : BddBelow S := ⟨-2, fun c hc => hc.1.1⟩
  set c := sInf S with hcdef
  have hcS : c ∈ S := hSc.csInf_mem ⟨_, hm1⟩ hbdd
  have hc1 : c ≤ -1 := csInf_le hbdd hm1
  have hlow : ∀ c' ∈ Icc (-2 : ℝ) 0, c' < c → ∀ k, 2 ≤ k → k ≤ p → 0 < orb c' k := by
    intro c' hc' hlt k hk1 hk2
    by_contra hneg
    push Not at hneg
    have hmem : c' ∈ S := ⟨hc', by
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨k, Finset.mem_Icc.2 ⟨hk1, hk2⟩, hneg⟩⟩
    exact absurd (csInf_le hbdd hmem) (not_le.2 hlt)
  obtain ⟨⟨hc2, hc0⟩, hcU⟩ := hcS
  simp only [mem_iUnion, mem_ofPred_eq] at hcU
  obtain ⟨k, hk, hck⟩ := hcU
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
  have hcne : (-2 : ℝ) ≠ c := by
    intro h
    rw [← h, orb_neg_two k hk1] at hck
    norm_num at hck
  have hnonneg : ∀ j, 2 ≤ j → j ≤ p → 0 ≤ orb c j := by
    intro j hj1 hj2
    have hcl : IsClosed {c' : ℝ | 0 ≤ orb c' j} := isClosed_le continuous_const (continuous_orb j)
    have hsub : Ico (-2) c ⊆ {c' | 0 ≤ orb c' j} := fun c' hc' =>
      (hlow c' ⟨hc'.1, by linarith [hc'.2]⟩ hc'.2 j hj1 hj2).le
    have := hcl.closure_subset_iff.2 hsub
    rw [closure_Ico hcne] at this
    exact this ⟨hc2, le_rfl⟩
  have hk_eq : ∀ j, 2 ≤ j → j ≤ p → orb c j ≤ 0 → j = p := by
    intro j hj1 hj2 hj
    have h0 : orb c j = 0 := le_antisymm hj (hnonneg j hj1 hj2)
    by_contra hne
    have := hnonneg (j + 1) (by omega) (by omega)
    rw [orb_succ, h0] at this
    linarith
  have hkp := hk_eq k hk1 hk2 hck
  subst hkp
  refine ⟨c, lt_of_le_of_ne hc2 hcne, hc1, le_antisymm hck (hnonneg k (by omega) le_rfl), ?_⟩
  intro j hj1 hj2
  by_contra h
  push Not at h
  exact absurd (hk_eq j hj1 hj2.le h) (by omega)

/-- **The order of the critical orbit**: `x_2 > x_3 > ⋯ > x_p`. -/
theorem orb_succ_lt {c : ℝ} {p : ℕ} (hc2 : -2 < c) (hc0 : c < 0)
    (hpos : ∀ j, 2 ≤ j → j < p → 0 < orb c j) : ∀ j, 2 ≤ j → j < p → orb c (j + 1) < orb c j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    rw [orb_succ, orb_two]
    have h : c ^ 2 * (c * (c + 2)) < 0 :=
      mul_neg_of_pos_of_neg (by nlinarith) (mul_neg_of_neg_of_pos hc0 (by linarith))
    have e : (c ^ 2 + c) ^ 2 + c - (c ^ 2 + c) = c ^ 2 * (c * (c + 2)) := by ring
    linarith
  | succ j hj ih =>
    intro hjp
    have h1 := ih (by omega)
    have h2 : 0 < orb c (j + 1) + orb c j := add_pos (hpos _ (by omega) hjp) (hpos _ hj (by omega))
    have e : orb c (j + 1 + 1) - orb c (j + 1) =
        (orb c (j + 1) - orb c j) * (orb c (j + 1) + orb c j) := by
      rw [orb_succ c (j + 1), orb_succ c j]; ring
    have : (orb c (j + 1) - orb c j) * (orb c (j + 1) + orb c j) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) h2
    linarith

/-- The marked points of `[c, c² + c]` in increasing order: `pt 0 = x_1 = c`,
`pt (j + 1) = x_{p - j}` (so `pt 1 = x_p = 0` and `pt (p - 1) = x_2 = c² + c`). -/
def hubbardPt (c : ℝ) (p : ℕ) : ℕ → ℝ
  | 0 => c
  | j + 1 => orb c (p - j)

open scoped Classical in
/-- The **transition matrix of the Markov partition** of `[pt 0, pt m]` into the intervals
`I_j = [pt j, pt (j + 1)]`, `j < m`, for the map `f`: the entry `(j, k)` is `1` iff
`I_k ⊆ f(I_j)`. -/
noncomputable def markovMatrix (f : ℝ → ℝ) (pt : ℕ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  fun j k => if Icc (pt k) (pt (k + 1)) ⊆ f '' Icc (pt j) (pt (j + 1)) then 1 else 0

section Centre

variable {c : ℝ} {p : ℕ} (hp : 3 ≤ p) (hc2 : -2 < c) (hc0 : c < 0) (hcp : orb c p = 0)
  (hpos : ∀ j, 2 ≤ j → j < p → 0 < orb c j)
include hp hc2 hc0 hcp hpos

theorem hubbardPt_lt_succ : ∀ j, j + 1 ≤ p - 1 → hubbardPt c p j < hubbardPt c p (j + 1)
  | 0, _ => by simp only [hubbardPt, Nat.sub_zero, hcp]; exact hc0
  | i + 1, hi => by
    simp only [hubbardPt]
    have := orb_succ_lt hc2 hc0 hpos (p - i - 1) (by omega) (by omega)
    rwa [show p - i - 1 + 1 = p - i by omega, show p - i - 1 = p - (i + 1) by omega] at this

theorem hubbardPt_lt {a b : ℕ} (hab : a < b) (hb : b ≤ p - 1) :
    hubbardPt c p a < hubbardPt c p b := by
  induction b, hab using Nat.le_induction with
  | base => exact hubbardPt_lt_succ hp hc2 hc0 hcp hpos a (by omega)
  | succ b hab ih =>
    exact (ih (by omega)).trans (hubbardPt_lt_succ hp hc2 hc0 hcp hpos b (by omega))

theorem hubbardPt_le {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p - 1) :
    hubbardPt c p a ≤ hubbardPt c p b := by
  rcases hab.lt_or_eq with h | rfl
  · exact (hubbardPt_lt hp hc2 hc0 hcp hpos h hb).le
  · exact le_rfl

omit hc2 hc0 hcp hpos in
theorem hubbardPt_last : hubbardPt c p (p - 1) = c ^ 2 + c := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
  simp only [show q + 3 - 1 = (q + 1) + 1 by omega, hubbardPt, show q + 3 - (q + 1) = 2 by omega,
    orb_two]

theorem hubbardPt_nonneg {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ p - 1) : 0 ≤ hubbardPt c p j := by
  have h1 : hubbardPt c p 1 = 0 := by simp [hubbardPt, hcp]
  rw [← h1]
  exact hubbardPt_le hp hc2 hc0 hcp hpos hj1 hj

omit hp hc2 hc0 hpos in
/-- `f_c` maps `pt (i + 1)` to `pt i`. -/
theorem map_hubbardPt {i : ℕ} (hi : i + 1 ≤ p - 1) :
    hubbardPt c p (i + 1) ^ 2 + c = hubbardPt c p i := by
  rcases i with _ | i
  · simp [hubbardPt, hcp]
  · simp only [hubbardPt]
    rw [← orb_succ, show p - (i + 1) + 1 = p - i by omega]

omit hp hc2 hcp hpos in
/-- The image of the interval `[c, 0]`: it contains `[c, c² + c]`. -/
theorem image_first (x : ℝ) (hx : x ∈ Icc c (c ^ 2 + c)) :
    x ∈ (fun y => y ^ 2 + c) '' Icc c 0 := by
  have h := intermediate_value_Icc' (f := fun y : ℝ => y ^ 2 + c) hc0.le
    (Continuous.continuousOn (by fun_prop))
  apply h
  simpa using hx

omit hp hc2 hc0 hcp hpos in
/-- On `[a, b] ⊆ [0, ∞)` the image is exactly `[a² + c, b² + c]`. -/
theorem image_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (fun y => y ^ 2 + c) '' Icc a b = Icc (a ^ 2 + c) (b ^ 2 + c) := by
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨by nlinarith [hy.1], by nlinarith [hy.2, hy.1]⟩
  · exact intermediate_value_Icc (f := fun y : ℝ => y ^ 2 + c) hab
      (Continuous.continuousOn (by fun_prop))

/-- **The transition matrix of the real centre is the chain matrix.** -/
theorem markovMatrix_eq_chainMatrix :
    markovMatrix (fun y => y ^ 2 + c) (hubbardPt c p) (p - 1) = chainMatrix (p - 1) := by
  funext j k
  have hj := j.isLt
  have hk := k.isLt
  simp only [markovMatrix, chainMatrix]
  congr 1
  apply propext
  rcases Nat.eq_zero_or_eq_succ_pred (j : ℕ) with h0 | hs
  · -- the first interval `[c, 0]` covers everything
    simp only [h0, true_or, iff_true]
    intro x hx
    have h1 : c ≤ hubbardPt c p k := hubbardPt_le hp hc2 hc0 hcp hpos (a := 0) (b := k) (by omega)
      (by omega)
    have h2 : hubbardPt c p (k + 1) ≤ hubbardPt c p (p - 1) :=
      hubbardPt_le hp hc2 hc0 hcp hpos (by omega) le_rfl
    rw [hubbardPt_last hp] at h2
    have hx' : x ∈ Icc c (c ^ 2 + c) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have := image_first hc0 x hx'
    simpa [hubbardPt, hcp] using this
  · -- the interval `I_{i+1}` maps onto `I_i`
    set i := (j : ℕ) - 1 with hi
    have hji : (j : ℕ) = i + 1 := hs
    have himg : (fun y => y ^ 2 + c) '' Icc (hubbardPt c p j) (hubbardPt c p (j + 1)) =
        Icc (hubbardPt c p i) (hubbardPt c p (i + 1)) := by
      rw [image_pos (hubbardPt_nonneg hp hc2 hc0 hcp hpos (j := j) (by omega) (by omega))
        (hubbardPt_le hp hc2 hc0 hcp hpos (a := j) (b := j + 1) (by omega) (by omega)), hji,
        map_hubbardPt hcp (i := i) (by omega), map_hubbardPt hcp (i := i + 1) (by omega)]
    rw [himg]
    have hcond : ((j : ℕ) = 0 ∨ (j : ℕ) = (k : ℕ) + 1) ↔ (k : ℕ) = i := by omega
    rw [hcond]
    constructor
    · intro hsub
      have hkk : hubbardPt c p k ≤ hubbardPt c p (k + 1) :=
        hubbardPt_le hp hc2 hc0 hcp hpos (by omega) (by omega)
      have h1 := (hsub ⟨le_rfl, hkk⟩).1
      have h2 := (hsub ⟨hkk, le_rfl⟩).2
      have hle1 : i ≤ k := by
        by_contra h
        exact absurd h1 (not_le.2 (hubbardPt_lt hp hc2 hc0 hcp hpos (not_le.1 h) (by omega)))
      have hle2 : (k : ℕ) + 1 ≤ i + 1 := by
        by_contra h
        exact absurd h2 (not_le.2 (hubbardPt_lt hp hc2 hc0 hcp hpos (not_le.1 h) (by omega)))
      omega
    · intro hki
      rw [hki]

end Centre

/-- **R36 on the Hubbard matrices of real centres.** For every `p ≥ 3` there is a real centre
`c ∈ (-2, -1]` of period `p` (kneading `L R^{p-2} C`) whose Markov transition matrix on
`[c, c² + c]` is the chain matrix of size `p - 1`: primitive, with transition digraph of diameter
`p - 2` and Perron root in `(3/2, 2)`. -/
theorem realCentre_markov {p : ℕ} (hp : 3 ≤ p) :
    ∃ c : ℝ, -2 < c ∧ c ≤ -1 ∧ orb c p = 0 ∧ (∀ j, 2 ≤ j → j < p → 0 < orb c j) ∧
      markovMatrix (fun y => y ^ 2 + c) (hubbardPt c p) (p - 1) = chainMatrix (p - 1) ∧
      (chainMatrix (p - 1)).IsPrimitive ∧ digraphDiam (chainRel (p - 1)) = p - 2 ∧
      ∃ lam : ℝ, 3 / 2 < lam ∧ lam < 2 ∧ IsPerronRoot (chainMatrixR (p - 1)) lam := by
  obtain ⟨c, hc2, hc1, hcp, hpos⟩ := exists_realCentre hp
  refine ⟨c, hc2, hc1, hcp, hpos,
    markovMatrix_eq_chainMatrix hp hc2 (by linarith) hcp hpos,
    chainMatrix_isPrimitive (by omega), by rw [digraphDiam_chain]; omega,
    exists_isPerronRoot_chain (by omega)⟩

end MLC.Foundations.Glue
