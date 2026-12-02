import Mlc.Foundations.FNewPrimitiveMatrix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic

/-!
# Primitive Markov matrices with diameter `p - 2` and entropy near `log 2` (R36 refuted)

Register entry R36 asks for absolute constants `C, r` such that every primitive Hubbard matrix of
period `p ≥ 2` (at most `2p` states) with Perron–Frobenius eigenvalue `λ > 1 + r log p/(C p)` has
`D · log λ ≤ r log p`, `D` the diameter of its transition digraph. The numerics of agent `num`
(`docs/experiments/satellite/r36_hubbard.py`) single out the real centres with kneading
`L R^{p-2} C`, whose transition matrices are the **chain matrices** (`chainMatrix (p - 1)`):

  `A 0 j = 1` for all `j`, `A (k+1) k = 1`, all other entries `0`

(the companion matrix of `x^{p-1} - x^{p-2} - ⋯ - 1`). File `FGlueRealCentre` proves that these
are the transition matrices of the Markov partitions of real centres `c` of period `p`.

Proved here, with elementary arguments only (no spectral theory):

* `chainMatrix_isPrimitive`: `A ^ n > 0` entrywise (`n` the size; via agent `new`'s walks
  `New.Reach` and `New.pow_pos_iff_reach`);
* `digraphDiam_chain`: the diameter of the transition digraph is exactly `n - 1 = p - 2`
  (`digraphDiam R`: the least `D` such that every vertex reaches every vertex by a walk of
  length `≤ D`, that is the maximum of the shortest-walk distances);
* `IsPerronRoot A r`: `r` is an eigenvalue of `A` with an entrywise positive eigenvector. For a
  nonnegative matrix such an `r` is unique (`isPerronRoot_unique`) and is the spectral radius:
  every complex eigenvalue `μ` has `|μ| ≤ r` (`norm_le_of_isPerronRoot`); so it is the
  Perron–Frobenius eigenvalue (Seneta, *Non-negative matrices and Markov chains*, Thm 1.1).
  `le_of_isPerronRoot` is the Collatz–Wielandt lower bound `A v ≥ c v, v > 0 ⇒ c ≤ r`.
* `exists_isPerronRoot_chain`, `isPerronRoot_chain_bounds`: the chain matrix of size `n ≥ 2` has a
  Perron root, the root of `x^n (2 - x) = 1` in `(3/2, 2)`, with eigenvector `(x^{n-1-i})_i`;
* **`not_R36`**: for all `C, r > 0` the claim of R36 fails on this family, since
  `D log λ ≥ (p - 2) log(3/2)` while `r log p = O(√p)`.
-/

namespace MLC.Foundations.Glue

open Matrix Finset

/-! ### The chain matrix and its digraph -/

/-- The **chain matrix** of size `n`: first row all ones, ones on the subdiagonal `A (k+1) k`. -/
def chainMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if (i : ℕ) = 0 ∨ (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- The edge relation of the transition digraph of `chainMatrix n` (`i → j` iff `A i j > 0`). -/
def chainRel (n : ℕ) (i j : Fin n) : Prop := (i : ℕ) = 0 ∨ (i : ℕ) = (j : ℕ) + 1

variable {n : ℕ}

theorem chainMatrix_nonneg (i j : Fin n) : 0 ≤ chainMatrix n i j := by
  unfold chainMatrix; split_ifs <;> norm_num

theorem chainMatrix_pos_iff (i j : Fin n) : 0 < chainMatrix n i j ↔ chainRel n i j := by
  unfold chainMatrix chainRel
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => one_pos⟩
  · exact ⟨fun h' => absurd h' (lt_irrefl 0), fun h' => absurd h' h⟩

theorem chainRel_eq : (fun a b => 0 < chainMatrix n a b) = chainRel n := by
  funext a b; exact propext (chainMatrix_pos_iff a b)

/-- Walking down the chain: `i → i-1 → ⋯ → i-k`. -/
theorem reach_descend : ∀ (k : ℕ) (i z : Fin n), (z : ℕ) + k = i → New.Reach (chainRel n) k i z
  | 0, i, z, h => New.reach_zero.2 (Fin.ext (by omega))
  | k + 1, i, z, h => New.reach_succ.2
      ⟨⟨z + 1, by omega⟩, reach_descend k i _ (by simp; omega), Or.inr rfl⟩

/-- Walks of length `k ≤ i` from `i` are forced: they end at `i - k`. -/
theorem reach_descend_unique : ∀ (k : ℕ) (i z : Fin n), k ≤ i → New.Reach (chainRel n) k i z →
    (z : ℕ) = i - k
  | 0, i, z, _, h => by rw [New.reach_zero] at h; subst h; simp
  | k + 1, i, y, hk, h => by
    obtain ⟨z, hz, hzy⟩ := New.reach_succ.1 h
    have := reach_descend_unique k i z (by omega) hz
    rcases hzy with h0 | h1 <;> omega

/-- The self-loop at the vertex `0`. -/
theorem reach_loop (hn : 0 < n) : ∀ k, New.Reach (chainRel n) k ⟨0, hn⟩ ⟨0, hn⟩
  | 0 => New.reach_zero.2 rfl
  | k + 1 => New.reach_succ.2 ⟨_, reach_loop hn k, Or.inl rfl⟩

/-- Every vertex reaches every vertex by a walk of length exactly `n`. -/
theorem reach_all (i j : Fin n) : New.Reach (chainRel n) n i j := by
  have hn : 0 < n := i.pos
  have h1 : New.Reach (chainRel n) i i ⟨0, hn⟩ := reach_descend _ _ _ (by simp)
  have h3 : New.Reach (chainRel n) 1 ⟨0, hn⟩ j := New.reach_one.2 (Or.inl rfl)
  have := (h1.trans (reach_loop hn (n - 1 - i))).trans h3
  have he : (i : ℕ) + (n - 1 - i) + 1 = n := by omega
  rwa [he] at this

/-- **The chain matrices are primitive**: `A ^ n > 0` entrywise. -/
theorem chainMatrix_isPrimitive (hn : 0 < n) : (chainMatrix n).IsPrimitive := by
  refine ⟨chainMatrix_nonneg, n, hn, fun i j => ?_⟩
  rw [New.pow_pos_iff_reach chainMatrix_nonneg, chainRel_eq]
  exact reach_all i j

/-! ### The diameter of a digraph -/

/-- `D` bounds the distances of the digraph of `R`: every vertex reaches every vertex by a walk of
length at most `D`. -/
def IsDistBound {V : Type*} (R : V → V → Prop) (D : ℕ) : Prop :=
  ∀ x y, ∃ k ≤ D, New.Reach R k x y

/-- The **diameter** of a strongly connected digraph: the least common bound of the shortest-walk
distances, i.e. `max_{x,y} dist(x, y)` (it is `0` by convention when no bound exists; no theorem
below uses that case). -/
noncomputable def digraphDiam {V : Type*} (R : V → V → Prop) : ℕ := sInf {D | IsDistBound R D}

theorem isDistBound_chain : IsDistBound (chainRel n) (n - 1) := by
  intro x y
  have hy := y.isLt
  by_cases h : (y : ℕ) ≤ x
  · exact ⟨x - y, by omega, reach_descend _ x y (by omega)⟩
  · have hn : 0 < n := x.pos
    refine ⟨x + 1, by omega, ?_⟩
    exact (reach_descend x x ⟨0, hn⟩ (by simp)).trans (New.reach_one.2 (Or.inl rfl))

/-- No walk of length `< n - 1` joins `n - 2` to `n - 1`. -/
theorem not_isDistBound_chain {D : ℕ} (hD : D < n - 1) : ¬ IsDistBound (chainRel n) D := by
  intro h
  obtain ⟨k, hk, hr⟩ := h ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
  have := reach_descend_unique k _ _ (by simp; omega) hr
  simp at this
  omega

/-- **The diameter of the transition digraph of `chainMatrix n` is `n - 1`.** -/
theorem digraphDiam_chain : digraphDiam (chainRel n) = n - 1 := by
  apply le_antisymm (Nat.sInf_le isDistBound_chain)
  refine le_csInf ⟨_, isDistBound_chain⟩ fun D hD => ?_
  by_contra h
  exact not_isDistBound_chain (not_le.1 h) hD

/-! ### Perron roots without spectral theory -/

variable {ι : Type*} [Fintype ι]

/-- `r` is a **Perron root** of the real matrix `A`: an eigenvalue with an entrywise positive
eigenvector. -/
def IsPerronRoot (A : Matrix ι ι ℝ) (r : ℝ) : Prop :=
  ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ A *ᵥ u = r • u

/-- **Collatz–Wielandt lower bound.** If `A ≥ 0`, `r` is a Perron root of `A`, and `A v ≥ c v` for
a positive vector `v`, then `c ≤ r`. -/
theorem le_of_isPerronRoot [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {r : ℝ}
    (hr : IsPerronRoot A r) {c : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hcv : ∀ i, c * v i ≤ (A *ᵥ v) i) : c ≤ r := by
  obtain ⟨u, hu, hAu⟩ := hr
  obtain ⟨i₀, -, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun i => u i / v i) Finset.univ_nonempty
  set t := u i₀ / v i₀ with ht_def
  have ht : 0 < t := div_pos (hu i₀) (hv i₀)
  have hle : ∀ j, t * v j ≤ u j := fun j => by
    have := hmin j (Finset.mem_univ j)
    rwa [le_div_iff₀ (hv j)] at this
  have h1 : (A *ᵥ u) i₀ = r * u i₀ := by rw [hAu]; simp
  have h2 : t * (A *ᵥ v) i₀ ≤ (A *ᵥ u) i₀ := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    calc t * (A i₀ j * v j) = A i₀ j * (t * v j) := by ring
      _ ≤ A i₀ j * u j := mul_le_mul_of_nonneg_left (hle j) (hA i₀ j)
  have h3 : t * v i₀ = u i₀ := div_mul_cancel₀ _ (hv i₀).ne'
  have : c * u i₀ ≤ r * u i₀ :=
    calc c * u i₀ = t * (c * v i₀) := by rw [← h3]; ring
      _ ≤ t * (A *ᵥ v) i₀ := mul_le_mul_of_nonneg_left (hcv i₀) ht.le
      _ ≤ (A *ᵥ u) i₀ := h2
      _ = r * u i₀ := h1
  exact le_of_mul_le_mul_right this (hu i₀)

/-- A nonnegative matrix has at most one Perron root. -/
theorem isPerronRoot_unique [Nonempty ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {r s : ℝ}
    (hr : IsPerronRoot A r) (hs : IsPerronRoot A s) : r = s := by
  obtain ⟨u, hu, hAu⟩ := hr
  obtain ⟨v, hv, hAv⟩ := hs
  apply le_antisymm
  · exact le_of_isPerronRoot hA ⟨v, hv, hAv⟩ hu fun i => by rw [hAu]; simp
  · exact le_of_isPerronRoot hA ⟨u, hu, hAu⟩ hv fun i => by rw [hAv]; simp

/-- **The Perron root is the spectral radius**: every complex eigenvalue `μ` of a nonnegative
matrix with a Perron root `r` satisfies `|μ| ≤ r`. -/
theorem norm_le_of_isPerronRoot {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {r : ℝ}
    (hr : IsPerronRoot A r) {μ : ℂ} {x : ι → ℂ} (hx : x ≠ 0)
    (hAx : (A.map (fun a : ℝ => (a : ℂ))) *ᵥ x = μ • x) : ‖μ‖ ≤ r := by
  obtain ⟨u, hu, hAu⟩ := hr
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hx
  haveI : Nonempty ι := ⟨j₀⟩
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i => ‖x i‖ / u i) Finset.univ_nonempty
  set s := ‖x i₀‖ / u i₀ with hs_def
  have hle : ∀ j, ‖x j‖ ≤ s * u j := fun j => by
    have := hmax j (Finset.mem_univ j)
    rwa [div_le_iff₀ (hu j)] at this
  have hs : 0 < s := lt_of_lt_of_le (div_pos (norm_pos_iff.2 hj₀) (hu j₀))
    (hmax j₀ (Finset.mem_univ j₀))
  have hxi : s * u i₀ = ‖x i₀‖ := div_mul_cancel₀ _ (hu i₀).ne'
  have hxpos : 0 < ‖x i₀‖ := hxi ▸ mul_pos hs (hu i₀)
  have h1 : ‖μ‖ * ‖x i₀‖ ≤ r * ‖x i₀‖ := by
    have e1 : ‖μ‖ * ‖x i₀‖ = ‖((A.map (fun a : ℝ => (a : ℂ))) *ᵥ x) i₀‖ := by
      rw [hAx]; simp
    have e2 : (A *ᵥ u) i₀ = r * u i₀ := by rw [hAu]; simp
    rw [e1]
    calc ‖((A.map (fun a : ℝ => (a : ℂ))) *ᵥ x) i₀‖
        = ‖∑ j, ((A i₀ j : ℝ) : ℂ) * x j‖ := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j, ‖((A i₀ j : ℝ) : ℂ) * x j‖ := norm_sum_le _ _
      _ = ∑ j, A i₀ j * ‖x j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA i₀ j)]
      _ ≤ ∑ j, A i₀ j * (s * u j) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) (hA i₀ j)
      _ = s * (A *ᵥ u) i₀ := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = r * ‖x i₀‖ := by rw [e2, ← hxi]; ring
  exact le_of_mul_le_mul_right h1 hxpos

/-! ### The Perron root of the chain matrix -/

/-- The chain matrix over `ℝ`. -/
def chainMatrixR (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := (chainMatrix n).map (fun a : ℤ => (a : ℝ))

theorem chainMatrixR_nonneg (i j : Fin n) : 0 ≤ chainMatrixR n i j := by
  simp only [chainMatrixR, Matrix.map_apply]
  exact_mod_cast chainMatrix_nonneg i j

theorem chainMatrixR_mulVec_zero (u : Fin n → ℝ) (i : Fin n) (hi : (i : ℕ) = 0) :
    (chainMatrixR n *ᵥ u) i = ∑ j, u j := by
  simp [chainMatrixR, chainMatrix, Matrix.mulVec, dotProduct, hi]

theorem chainMatrixR_mulVec_succ (u : Fin n → ℝ) (i : Fin n) {k : ℕ} (hk : k < n)
    (hi : (i : ℕ) = k + 1) : (chainMatrixR n *ᵥ u) i = u ⟨k, hk⟩ := by
  simp only [chainMatrixR, chainMatrix, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp [hi]
  · intro j _ hj
    have : ¬ ((i : ℕ) = 0 ∨ (i : ℕ) = (j : ℕ) + 1) := by
      rintro (h | h)
      · omega
      · exact hj (Fin.ext (by simp; omega))
    simp [this]
  · simp

/-- The root of `x^n (2 - x) = 1` in `(3/2, 2)`, for `n ≥ 2`. -/
theorem exists_chainRoot (hn : 2 ≤ n) : ∃ x : ℝ, 3 / 2 < x ∧ x < 2 ∧ x ^ n * (2 - x) = 1 := by
  set f : ℝ → ℝ := fun x => x ^ n * (2 - x) - 1 with hf
  have hcont : ContinuousOn f (Set.Icc (3 / 2) 2) := by fun_prop
  have hpow : (3 / 2 : ℝ) ^ 2 ≤ (3 / 2) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hfa : 0 < f (3 / 2) := by simp only [hf]; nlinarith
  have hfb : f 2 = -1 := by simp [hf]
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' (by norm_num) hcont
    (show (0 : ℝ) ∈ Set.Icc (f 2) (f (3 / 2)) from ⟨by rw [hfb]; norm_num, hfa.le⟩)
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, by simp only [hf] at hfx; linarith⟩
  · rintro rfl; linarith
  · rintro rfl; rw [hfb] at hfx; norm_num at hfx

/-- **The chain matrix has a Perron root** `x ∈ (3/2, 2)`, with eigenvector `(x^{n-1-i})_i`. -/
theorem exists_isPerronRoot_chain (hn : 2 ≤ n) :
    ∃ x : ℝ, 3 / 2 < x ∧ x < 2 ∧ IsPerronRoot (chainMatrixR n) x := by
  obtain ⟨x, hx1, hx2, hx⟩ := exists_chainRoot hn
  refine ⟨x, hx1, hx2, fun i => x ^ (n - 1 - (i : ℕ)), fun i => by positivity, ?_⟩
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  rcases Nat.eq_zero_or_eq_succ_pred (i : ℕ) with h0 | hs
  · rw [chainMatrixR_mulVec_zero _ i h0, h0]
    have hsum : ∑ j : Fin n, x ^ (n - 1 - (j : ℕ)) = x ^ n := by
      rw [Fin.sum_univ_eq_sum_range (fun j => x ^ (n - 1 - j)) n,
        Finset.sum_range_reflect (fun j => x ^ j) n, geom_sum_eq (by linarith) n,
        div_eq_iff (sub_ne_zero.2 (by linarith))]
      linear_combination hx
    rw [hsum, Nat.sub_zero, ← pow_succ', Nat.sub_add_cancel (by omega)]
  · have hk : (i : ℕ) - 1 < n := by omega
    rw [chainMatrixR_mulVec_succ _ i hk (by omega)]
    simp only
    rw [← pow_succ']
    congr 1
    have := i.isLt
    omega

/-- Every Perron root of the chain matrix of size `n ≥ 2` lies in `(3/2, 2)`. -/
theorem isPerronRoot_chain_bounds (hn : 2 ≤ n) {r : ℝ} (hr : IsPerronRoot (chainMatrixR n) r) :
    3 / 2 < r ∧ r < 2 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, hx1, hx2, hx⟩ := exists_isPerronRoot_chain hn
  rw [isPerronRoot_unique chainMatrixR_nonneg hr hx]
  exact ⟨hx1, hx2⟩

/-! ### R36 fails on the chain family -/

/-- **The claim of register entry R36 on the chain family** (period `p ≥ 3`, `p - 1 ≤ 2p` states,
primitive by `chainMatrix_isPrimitive`): for every Perron root `λ > 1 + r log p/(C p)`, the
diameter `D` of the transition digraph satisfies `D log λ ≤ r log p`. -/
def R36ChainClaim (C r : ℝ) : Prop :=
  ∀ p : ℕ, 3 ≤ p → ∀ lam : ℝ, IsPerronRoot (chainMatrixR (p - 1)) lam →
    1 + r * Real.log p / (C * p) < lam →
      (digraphDiam (chainRel (p - 1)) : ℝ) * Real.log lam ≤ r * Real.log p

/-- **R36 is false**: for all constants `C, r > 0` the claim fails on the chain matrices. -/
theorem not_R36 (C r : ℝ) (hC : 0 < C) (hr : 0 < r) : ¬ R36ChainClaim C r := by
  intro h
  set M : ℝ := 6 * r + 4 * r / C + 4 with hM
  have hM4 : 4 ≤ M := by have : 0 ≤ 4 * r / C := by positivity
                         linarith
  set p : ℕ := ⌈M ^ 2⌉₊ + 3 with hp
  have hp3 : 3 ≤ p := by omega
  have hpM : M ^ 2 ≤ (p : ℝ) := by
    have := Nat.le_ceil (M ^ 2)
    simp only [hp, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  set s := Real.sqrt p with hs
  have hsM : M ≤ s := (Real.le_sqrt (by linarith) hp0.le).2 hpM
  have hs0 : 0 < s := by linarith
  have hss : s ^ 2 = p := Real.sq_sqrt hp0.le
  -- `log p ≤ 2 √p`
  have hlog : Real.log p ≤ 2 * s := by
    have h1 := Real.log_sqrt hp0.le
    have h2 := Real.log_le_sub_one_of_pos hs0
    rw [← hs] at h1
    linarith
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  obtain ⟨lam, hl1, -, hlam⟩ := exists_isPerronRoot_chain (n := p - 1) (by omega)
  -- the threshold of R36 is below `3/2`
  have hthr : 1 + r * Real.log p / (C * p) < lam := by
    have hCs : 4 * r < C * s := by
      have : 4 * r / C < s := by linarith
      rw [div_lt_iff₀ hC] at this
      linarith
    have : r * Real.log p / (C * p) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : r * Real.log p ≤ r * (2 * s) := mul_le_mul_of_nonneg_left hlog hr.le
      have h2 : 4 * r * s < C * s * s := mul_lt_mul_of_pos_right hCs hs0
      have e : C * (p : ℝ) = C * s * s := by rw [mul_assoc, ← pow_two, hss]
      rw [e]
      linarith
    linarith
  have hD := h p hp3 lam hlam hthr
  rw [digraphDiam_chain, show p - 1 - 1 = p - 2 by omega, Nat.cast_sub (by omega)] at hD
  push_cast at hD
  -- `log λ > log (3/2) ≥ 1/3`
  have hl3 : 1 / 3 ≤ Real.log lam := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    have h2 := Real.log_le_log (by norm_num) hl1.le
    have h3 : (1 : ℝ) - (3 / 2)⁻¹ = 1 / 3 := by norm_num
    linarith
  have hp2 : (0 : ℝ) ≤ p - 2 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  have hlow : ((p : ℝ) - 2) / 3 ≤ ((p : ℝ) - 2) * Real.log lam := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hl3 hp2
  -- `(p - 2)/3 > 2 r √p ≥ r log p`
  have hbig : r * Real.log p < ((p : ℝ) - 2) / 3 := by
    have h1 : r * Real.log p ≤ r * (2 * s) := mul_le_mul_of_nonneg_left hlog hr.le
    have hCr : 0 ≤ 4 * r / C := by positivity
    have h2 : (6 * r + 4) * s ≤ s * s := mul_le_mul_of_nonneg_right (by linarith) hs0.le
    have e : s * s = p := by rw [← pow_two, hss]
    nlinarith
  linarith

end MLC.Foundations.Glue
