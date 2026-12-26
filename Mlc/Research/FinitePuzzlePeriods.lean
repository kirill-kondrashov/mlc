import Mlc.Research.CriticalSeparation
import Mlc.Research.RaySeparable

/-!
# Lemma T at every parameter with bounded puzzle periods

Let `Γ` be a finite graph of periodic rays of `f_c` that land at repelling points, at least two at every point. If some `f^q(0)`, `q ≥ 1`, is in all the pieces
`P_N(0)` of its puzzle, the least such `q` is a *puzzle period* of `c` (`PuzzlePeriod c q`). It is the time of the first return of the critical pieces of all
depths.

* **`raySeparable_of_puzzlePeriods_le`**: let `c ∈ M` be a limit of parameters off `M`, with all cycles repelling, and let the critical orbit not fall on a
  cycle. If the puzzle periods of `c` are bounded, `c` is ray-separable.
* **`nonempty_parameterRealization_of_puzzlePeriods_le`**: Lemma T holds at every `c ∈ M` whose puzzle periods are bounded, with no other hypothesis.
* `puzzlePeriod_le_of_falls`: the puzzle periods are bounded if the critical orbit is finite; so the hypothesis is not empty.

The proof. Let `D` bound the periods. By `exists_pair_of_critical` there are pairs of rational rays that separate `0` from `f^j(0)`, `1 ≤ j ≤ D + 1`. The images
of these rays that are periodic are a finite graph (`exists_graph_of_pairs`), and the pairs are in a preimage of it, so `f^j(0)`, `j ≤ D + 1`, is not in all the
pieces at `0` (`not_mem_famPiece_of_pair`). So the graph has no period `≤ D`, and hence no period: no `f^j(0)`, `j ≥ 1`, is in all the pieces at `0`.

No quadratic-like map and no straightening is used. That bounded puzzle periods are the same as "finitely renormalizable" with quadratic-like maps is not proved.
Theorem (F) of `docs/plans/finite_renormalization.md`. The proof has no independent reader.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ρ : ℝ} {I : Type*} {σ : I → I} {θ : I → ℝ} {A : I → ℂ} {E : I → ℝ → ℂ} {a b : ℝ} {v x y : ℂ} {K P : ℕ}

/-! ## A pair in a preimage of the graph -/

/-- **A pair whose images under `f^K` are in the graph separates the pieces of depth `K`.** -/
theorem not_mem_famPiece_of_pair (hc : c ∈ MandelbrotSet) (h₀ : RaySystem c σ θ (fun i s => dynRay c (θ i) s) A) (R : RepPair c a b v)
    (ha : ∃ i, θ i = 2 ^ K * a) (hb : ∃ i, θ i = 2 ^ K * b) (hx : PtSide (psiU c) a b v x) (hy : ¬ PtSide (psiU c) a b v y) :
    y ∉ famPiece (sysGraph σ θ) ρ K c x := by
  intro hmem
  have hray : ∀ {t s : ℝ}, (∃ i, θ i = 2 ^ K * t) → 0 < s → (fc c)^[K] (extRay (psiU c) t s) ∈ sysGraph σ θ c := by
    rintro t s ⟨i, hi⟩ hs
    rw [(isInvBottcher_psiU hc).iterate_extRay t hs K (2 ^ K * t) 0 (by simp), extRay_eq_dynRay, ← hi, h₀.graph_eq]
    exact ⟨i, Or.inr ⟨_, Real.one_lt_exp_iff.2 (by positivity), rfl⟩⟩
  have hv : (fc c)^[K] v ∈ sysGraph σ θ c := by
    obtain ⟨i, hi⟩ := ha
    have h1 := R.left.iterate hc K
    rw [← hi] at h1
    rw [h₀.graph_eq]
    exact ⟨i, Or.inl (tendsto_nhds_unique h1 (h₀.lands i))⟩
  -- the piece does not meet the rays of the pair
  have hoff : ∀ z ∈ famPiece (sysGraph σ θ) ρ K c x, PtSide (psiU c) a b v z ∨ PtSide (psiU c) b (a + 1) v z := fun z hz => by
    have h1 : (fc c)^[K] z ∉ sysGraph σ θ c := (connectedComponentIn_subset _ _ hz).2
    refine side_or_opposite hc R.lt R.len R.left R.right ?_
    rintro (rfl | ⟨s, hs, rfl | rfl⟩)
    · exact h1 hv
    · exact h1 (hray ha hs)
    · exact h1 (hray hb hs)
  have hxmem : x ∈ famPiece (sysGraph σ θ) ρ K c x := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hmem⟩)
  exact hy (isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_sideSet hc R.lt R.len R.left R.right)
    (isOpen_sideSet hc R.opp.lt R.opp.len R.opp.left R.opp.right) (disjoint_left.2 fun z h3 h4 => R.not_both hc h3 h4) hoff ⟨x, hxmem, hx⟩ hmem)

/-- **The images of the two rays of a pair stay different**, if no image of the landing point is critical. -/
lemma RepPair.two_pow_ne (hc : c ∈ MandelbrotSet) (N : ℕ) : ∀ {a b : ℝ} {v : ℂ}, RepPair c a b v → (∀ i, (fc c)^[i] v ≠ 0) →
    ∀ k : ℤ, (2 : ℝ) ^ N * b ≠ 2 ^ N * a + k := by
  induction N with
  | zero =>
    intro a b v R _ k h
    exact not_int_between R.lt R.len k (by simpa using h)
  | succ N ih =>
    intro a b v R h0 k h
    have h0' : ∀ i, (fc c)^[i] (fc c v) ≠ 0 := fun i => by rw [← Function.iterate_succ_apply]; exact h0 (i + 1)
    rw [pow_succ] at h
    rcases lt_trichotomy b (a + 1 / 2) with h1 | h1 | h1
    · exact ih (R.double hc h1) h0' k (by linear_combination h)
    · exact h0 0 (landing_eq_zero_of_half hc R.left (h1 ▸ R.right))
    · refine ih (R.opp.double hc (by linarith)) h0' (2 ^ (N + 1) - k) ?_
      push_cast; rw [pow_succ]; linear_combination -h

/-! ## The graph of finitely many pairs -/

/-- **A finite graph of periodic rays with the images of finitely many pairs.** Let all cycles be repelling, and let the critical orbit not fall on a cycle. For
finitely many pairs there are `K` and a finite system of periodic rays, at least two at every landing point, that has the images of all the rays under `f^K`. -/
theorem exists_graph_of_pairs (hc : c ∈ MandelbrotSet) (h0 : Reg c 0) {D : ℕ} (hD : 1 ≤ D) {a b : Fin D → ℝ} {v : Fin D → ℂ}
    (R : ∀ m, RepPair c (a m) (b m) (v m)) :
    ∃ (K n : ℕ) (σ : Fin n → Fin n) (θ : Fin n → ℝ) (A : Fin n → ℂ) (P : ℕ), 1 ≤ n ∧ 1 ≤ P ∧ (∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) ∧ (∀ i, σ^[P] i = i) ∧
      (∀ i, Lands c (θ i) (A i)) ∧ (∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k) ∧
      ∀ m, (∃ i, θ i = 2 ^ K * a m) ∧ ∃ i, θ i = 2 ^ K * b m := by
  classical
  have Pc : RegPt c c := ⟨h0, RegPt.value (y := 0) ⟨h0, h0⟩⟩
  choose k p l l' hp hl hl' _ using fun m => (R m).rep
  -- a common preperiod and a common period
  set K := ∑ m, k m with hK
  set P := ∏ m, p m with hP
  have hP1 : 1 ≤ P := Nat.succ_le_of_lt (Finset.prod_pos fun m _ => hp m)
  have hper : ∀ m (t : ℝ) (j : ℤ), (2 : ℝ) ^ p m * (2 ^ k m * t) = 2 ^ k m * t + j → ∃ j : ℤ, (2 : ℝ) ^ P * (2 ^ K * t) = 2 ^ K * t + j := by
    intro m t j hj
    obtain ⟨q, hq⟩ : p m ∣ P := Finset.dvd_prod_of_mem p (Finset.mem_univ m)
    obtain ⟨r, hr⟩ : ∃ r, K = r + k m := ⟨K - k m, by
      have := Finset.single_le_sum (f := k) (fun i _ => Nat.zero_le _) (Finset.mem_univ m); omega⟩
    obtain ⟨j', hj'⟩ := exists_period_mul (θ := 2 ^ k m * t) ⟨j, hj⟩ q
    refine ⟨2 ^ r * j', ?_⟩
    rw [hr, hq, pow_add 2 r]; push_cast
    linear_combination (2 : ℝ) ^ r * hj'
  -- the system on `Fin D × Bool × Fin P`
  let J := Fin D × Bool × Fin P
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let t : Fin D → Bool → ℝ := fun m s => if s then a m else b m
  have ht : ∀ m s, ∃ j : ℤ, (2 : ℝ) ^ P * (2 ^ K * t m s) = 2 ^ K * t m s + j := fun m s => by
    cases s
    · exact hper m _ _ (hl' m)
    · exact hper m _ _ (hl m)
  have hland : ∀ m s, Lands c (t m s) (v m) := fun m s => by
    cases s
    · exact (R m).right
    · exact (R m).left
  let σ₀ : J → J := fun i => (i.1, i.2.1, cycSucc P i.2.2)
  let θ₀ : J → ℝ := fun i => cycAngle (2 ^ K * t i.1 i.2.1) P i.2.2
  let A₀ : J → ℂ := fun i => (fc c)^[(i.2.2 : ℕ)] ((fc c)^[K] (v i.1))
  have hσ₀ : ∀ n i, σ₀^[n] i = (i.1, i.2.1, (cycSucc P)^[n] i.2.2) := fun n i => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
  have hσ : ∀ n i, (e ∘ σ₀ ∘ e.symm)^[n] i = e (σ₀^[n] (e.symm i)) := fun n i => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; simp
  have hfst : ∀ m s, θ₀ (m, s, ⟨0, hP1⟩) = 2 ^ K * t m s := fun m s => by
    show (2 : ℝ) ^ ((⟨0, hP1⟩ : Fin P) : ℕ) * _ = _
    simp
  refine ⟨K, Fintype.card J, e ∘ σ₀ ∘ e.symm, θ₀ ∘ e.symm, A₀ ∘ e.symm, P, Fintype.card_pos_iff.2 ⟨(⟨0, hD⟩, true, ⟨0, hP1⟩)⟩, hP1, fun i => ?_, fun i => ?_,
    fun i => ?_, fun i => ?_, fun m => ⟨⟨e (m, true, ⟨0, hP1⟩), ?_⟩, ⟨e (m, false, ⟨0, hP1⟩), ?_⟩⟩⟩
  · simp only [Function.comp_apply, Equiv.symm_apply_apply]
    obtain ⟨j, hj⟩ := ht (e.symm i).1 (e.symm i).2.1
    exact cycAngle_succ hj _
  · rw [hσ, hσ₀, cycSucc_period]; simp
  · exact ((hland _ _).iterate hc K).iterate hc _
  · obtain ⟨⟨m, s, q⟩, rfl⟩ := e.surjective i
    refine ⟨e (m, !s, q), by simp [A₀], fun j => ?_⟩
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have hne := (R m).two_pow_ne hc (q + K) ((R m).iterate_ne_zero hc Pc)
    show (2 : ℝ) ^ (q : ℕ) * (2 ^ K * t m (!s)) ≠ 2 ^ (q : ℕ) * (2 ^ K * t m s) + j
    intro h
    cases s
    · exact hne (-j) (by simp only [t, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at h; rw [pow_add]; push_cast; linear_combination -h)
    · exact hne j (by simp only [t, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at h; rw [pow_add]; linear_combination h)
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, hfst]; rfl
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, hfst]; rfl

/-! ## Puzzle periods -/

/-- **`q` is a puzzle period of `c`**: for some finite graph of periodic rays that land at repelling points, at least two at every point, `q ≥ 1` is the least
time such that `f^q(0)` is in all the pieces `P_N(0)`. -/
def PuzzlePeriod (c : ℂ) (q : ℕ) : Prop :=
  1 ≤ q ∧ ∃ (n : ℕ) (σ : Fin n → Fin n) (θ : Fin n → ℝ) (A : Fin n → ℂ) (p : ℕ) (ρ : ℝ), 1 ≤ n ∧ 1 ≤ p ∧ 0 < ρ ∧ (∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) ∧
    (∀ i, σ^[p] i = i) ∧ (∀ i, Lands c (θ i) (A i)) ∧ (∀ i, 1 < ‖deriv ((fc c)^[p]) (A i)‖) ∧ (∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k) ∧
    (∀ N, (fc c)^[q] 0 ∈ famPiece (sysGraph σ θ) ρ N c 0) ∧ ∀ j, 1 ≤ j → j < q → ∃ N, (fc c)^[j] 0 ∉ famPiece (sysGraph σ θ) ρ N c 0

/-- **Bounded puzzle periods give a separating graph**, if `c` is a limit of parameters off `M`, all cycles are repelling, and the critical orbit does not fall
on a cycle. -/
theorem raySeparable_of_puzzlePeriods_le (hc : c ∈ MandelbrotSet) (hcl : c ∈ closure (MandelbrotSet : Set ℂ)ᶜ) (h0 : Reg c 0)
    (hrep : ∀ q, 1 ≤ q → ∀ p, (fc c)^[q] p = p → 1 < ‖deriv ((fc c)^[q]) p‖) {D : ℕ} (hD : ∀ q, PuzzlePeriod c q → q ≤ D) : RaySeparable c := by
  classical
  choose a b v R h1 h2 using fun m : Fin (D + 1) => exists_pair_of_critical hc hcl h0 hrep (d := (m : ℕ) + 1) (by omega)
  obtain ⟨K, n, σ, θ, A, P, hn, hP, hθ, hper, hl, htwo, hK⟩ := exists_graph_of_pairs hc h0 (by omega) R
  have hrepA : ∀ i, 1 < ‖deriv ((fc c)^[P]) (A i)‖ := fun i => hrep P hP _ (by rw [iterate_land_of_lands hc hθ hl, hper])
  have h₀ := exists_raySystem hc hθ hl hP hrepA
  have hsep : ∀ j, 1 ≤ j → j ≤ D + 1 → ∃ N, (fc c)^[j] 0 ∉ famPiece (sysGraph σ θ) 1 N c 0 := fun j hj hjD => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact ⟨K, not_mem_famPiece_of_pair hc h₀ (R ⟨i, by omega⟩) (hK _).1 (hK _).2 (h1 _) (h2 ⟨i, by omega⟩)⟩
  refine ⟨n, σ, θ, A, P, 1, hn, hP, one_pos, hθ, hper, hl, htwo, ?_⟩
  by_contra hcon
  push Not at hcon
  -- the least return is a puzzle period
  obtain ⟨q, ⟨hq, hall⟩, hmin⟩ : ∃ q, (1 ≤ q ∧ ∀ N, (fc c)^[q] 0 ∈ famPiece (sysGraph σ θ) 1 N c 0) ∧
      ∀ j, j < q → ¬ (1 ≤ j ∧ ∀ N, (fc c)^[j] 0 ∈ famPiece (sysGraph σ θ) 1 N c 0) :=
    ⟨Nat.find hcon, Nat.find_spec hcon, fun j hj => Nat.find_min hcon hj⟩
  have hqD := hD q ⟨hq, n, σ, θ, A, P, 1, hn, hP, one_pos, hθ, hper, hl, hrepA, htwo, hall, fun j hj hjq => by
    by_contra h
    push Not at h
    exact hmin j hjq ⟨hj, h⟩⟩
  obtain ⟨N, hN⟩ := hsep q hq (by omega)
  exact hN (hall N)

/-- **The known cases.** Lemma T holds at `c ∈ M`, or `c` is a limit of parameters off `M`, all cycles are repelling, and the critical orbit does not fall on a
cycle. -/
theorem parameterRealization_or_regular (hc : c ∈ MandelbrotSet) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) ∨
      (c ∈ closure (MandelbrotSet : Set ℂ)ᶜ ∧ (∀ q, 1 ≤ q → ∀ p, (fc c)^[q] p = p → 1 < ‖deriv ((fc c)^[q]) p‖) ∧ Reg c 0) := by
  by_cases hint : c ∈ interior MandelbrotSet
  · exact Or.inl (MLC.Research.nonempty_parameterRealization_of_interior hint bud)
  by_cases hrep : ∀ q, 1 ≤ q → ∀ p, (fc c)^[q] p = p → 1 < ‖deriv ((fc c)^[q]) p‖
  swap
  · push Not at hrep
    obtain ⟨q, hq, p, hp, h1⟩ := hrep
    rcases h1.lt_or_eq with h1 | h1
    · exact (hint (mem_interior_of_attracting hq hp h1)).elim
    · exact Or.inl (nonempty_parameterRealization_of_indifferent_cycle hq hp h1 bud)
  by_cases h0 : Reg c 0
  · exact Or.inr ⟨by rw [closure_compl]; exact hint, hrep, h0⟩
  -- the critical orbit falls on a repelling cycle
  have h1 : ¬ ∀ i q, 1 ≤ q → (fc c)^[q] ((fc c)^[i] 0) = (fc c)^[i] 0 → ¬ 1 < ‖deriv ((fc c)^[q]) ((fc c)^[i] 0)‖ := fun h => h0 ⟨zero_mem_K hc, h⟩
  push Not at h1
  obtain ⟨i, q, hq, h2, -⟩ := h1
  have h3 : (fc c)^[q] ((fc c)^[i] c) = (fc c)^[i] c := by
    have h4 : (fc c)^[1] ((fc c)^[i] 0) = (fc c)^[i] c := by
      rw [← Function.iterate_add_apply, add_comm 1 i, Function.iterate_add_apply, Function.iterate_one, fc_zero_eq]
    have := iterate_cycle h2 1
    rwa [h4] at this
  exact Or.inl (nonempty_parameterRealization_of_falls_repelling h3 (hrep q hq _ h3) rfl bud)

/-- **Lemma T at every `c ∈ M` whose puzzle periods are bounded**, with no other hypothesis. -/
theorem nonempty_parameterRealization_of_puzzlePeriods_le (hc : c ∈ MandelbrotSet) {D : ℕ} (hD : ∀ q, PuzzlePeriod c q → q ≤ D)
    (bud : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := by
  rcases parameterRealization_or_regular hc bud with h | ⟨hcl, hrep, h0⟩
  · exact h
  · exact nonempty_parameterRealization_of_raySeparable hc (raySeparable_of_puzzlePeriods_le hc hcl h0 hrep hD) bud

/-- **The puzzle periods are bounded if the critical orbit is finite**, so the hypothesis of the last theorem is not empty. -/
theorem puzzlePeriod_le_of_falls {m n q : ℕ} (hm : 1 ≤ m) (e : (fc c)^[m + n] 0 = (fc c)^[n] 0) (h : PuzzlePeriod c q) : q ≤ m + n := by
  by_contra hq
  obtain ⟨-, k, σ, θ, A, p, ρ, -, -, -, -, -, -, -, -, hall, hmin⟩ := h
  obtain ⟨N, hN⟩ := hmin (q - m) (by omega) (by omega)
  refine hN ?_
  have h1 : (fc c)^[q - m] 0 = (fc c)^[q] 0 := by
    rw [show q - m = (q - m - n) + n by omega, Function.iterate_add_apply, ← e, ← Function.iterate_add_apply]
    congr 1; omega
  rw [h1]; exact hall N

end

end MLC.Quadratic
