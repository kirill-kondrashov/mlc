import Mlc.Research.NestModulus

/-!
# Lemma T at one parameter is local connectivity at that parameter

`Geometry.Transfer` (Lemma T) and `Geometry.VirtualTransfer` (Lemma VT) conclude with a parameter
realization `ParameterRealization M c b` of the canonical budget of a degeneration bound. This module
shows that a realization at `c` carries exactly the local connectivity of `M` at `c`, so the two
transfer lemmas have no slack: at each parameter where they apply they are pointwise MLC.

* `nonempty_parameterRealization_of_openBasis`: if `c` has arbitrarily small open neighbourhoods `U`
  with `U ∩ S` connected, every budget is realized at `c` (the nest is built by choosing the next
  neighbourhood inside a ball that lies in the previous one).
* `ParameterRealization.locallyConnectedAt` (in `ParameterGeometry.lean`): a realization of a budget
  with linear loss gives local connectivity of `S` at `c` in the weak sense (*connected im kleinen*).
* `nonempty_parameterRealization_of_interior`: at interior points every budget is realized, so Lemma T
  (and VT) are needed only on `∂M`.
* `realization_sandwich`: both together. Lemma T at `c` lies between the two pointwise forms of local
  connectivity of `M` at `c`, which coincide when they hold at every point (`LocallyConnectedSpace`).

What this means for the state diagram: no analysis of the degeneration alone can close Lemma T or VT on
a class without proving the local connectivity of `M` at the parameters of that class; a closure of a
transfer lemma on a subclass is the same as MLC on that subclass.
-/

namespace MLC.Research

open Set Metric Topology

noncomputable section

/-- **An open connected neighbourhood basis gives a realization of every budget.** -/
theorem nonempty_parameterRealization_of_openBasis {S : Set ℂ} {c : ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ U : Set ℂ, IsOpen U ∧ c ∈ U ∧ IsConnected (U ∩ S) ∧ U ⊆ ball c ε)
    (b : ReturnBudget) : Nonempty (ParameterRealization S c b) := by
  choose U hUo hUc hUconn hUsub using h
  -- a radius of a ball around `c` inside an open set that contains `c`
  have hrad : ∀ V : Set ℂ, IsOpen V → c ∈ V → ∃ ρ : ℝ, 0 < ρ ∧ ball c ρ ⊆ V := fun V hV hcV =>
    Metric.isOpen_iff.1 hV c hcV
  choose ρ hρpos hρsub using hrad
  -- radii: `r 0 = 1`, `r (n+1) = min (ρ of the piece n) (r n / 2)`
  let step : {r : ℝ // 0 < r} → {r : ℝ // 0 < r} := fun r =>
    ⟨min (ρ (U r.1 r.2) (hUo _ _) (hUc _ _)) (r.1 / 2),
      lt_min (hρpos _ _ _) (half_pos r.2)⟩
  let r : ℕ → {r : ℝ // 0 < r} := fun n => step^[n] ⟨1, one_pos⟩
  have hr_succ : ∀ n, r (n + 1) = step (r n) := fun n =>
    Function.iterate_succ_apply' step n ⟨1, one_pos⟩
  have hr_le : ∀ n, (r n).1 ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [hr_succ n]
      calc (step (r n)).1 ≤ (r n).1 / 2 := min_le_right _ _
        _ ≤ (1 / 2 : ℝ) ^ n / 2 := by linarith
        _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  let piece : ℕ → Set ℂ := fun n => U (r n).1 (r n).2
  have hnest : ∀ n, piece (n + 1) ⊆ piece n := by
    intro n
    show U (r (n + 1)).1 (r (n + 1)).2 ⊆ U (r n).1 (r n).2
    have e := hr_succ n
    have h1 : U (r (n + 1)).1 (r (n + 1)).2 ⊆ ball c (r (n + 1)).1 := hUsub _ _
    have h2 : (r (n + 1)).1 ≤ ρ (U (r n).1 (r n).2) (hUo _ _) (hUc _ _) := by
      rw [e]; exact min_le_left _ _
    exact h1.trans ((ball_subset_ball h2).trans (hρsub _ _ _))
  have hball : ∀ n, piece n ⊆ ball c ((1 / 2 : ℝ) ^ n) := fun n =>
    (hUsub _ _).trans (ball_subset_ball (hr_le n))
  let D : ConnectedNest S c :=
    { piece := piece
      open_piece := fun n => hUo _ _
      contains := fun n => hUc _ _
      connected := fun n => hUconn _ _
      compact_closure := fun n => by
        refine (isCompact_closedBall c 1).of_isClosed_subset isClosed_closure ?_
        refine closure_minimal ((hball n).trans (ball_subset_closedBall.trans ?_))
          isClosed_closedBall
        exact closedBall_subset_closedBall (pow_le_one₀ (by norm_num) (by norm_num))
      nested := hnest }
  have hshr : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → closure (D.piece n) ⊆ ball c ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn => ?_⟩
    have hle : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    refine (closure_minimal ((hball n).trans ball_subset_closedBall) isClosed_closedBall).trans ?_
    exact closedBall_subset_ball (lt_of_le_of_lt hle hN)
  exact ⟨⟨D, D.separationEstimate_of_shrinking hshr b.cost⟩⟩

/-- **Lemma T holds at the interior parameters.** At an interior point of `S` the balls inside the
interior form an open connected neighbourhood basis, so every budget is realized. This is the part of
Lemma T that needs no analysis; the field is needed only on the boundary `∂M`. -/
theorem nonempty_parameterRealization_of_interior {S : Set ℂ} {c : ℂ} (hc : c ∈ interior S)
    (b : ReturnBudget) : Nonempty (ParameterRealization S c b) := by
  obtain ⟨ρ, hρ, hρS⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  refine nonempty_parameterRealization_of_openBasis (fun ε hε => ?_) b
  refine ⟨ball c (min ε ρ), isOpen_ball, mem_ball_self (lt_min hε hρ), ?_,
    ball_subset_ball (min_le_left _ _)⟩
  have hsub : ball c (min ε ρ) ⊆ S :=
    (ball_subset_ball (min_le_right _ _)).trans (hρS.trans interior_subset)
  rw [inter_eq_left.2 hsub]
  exact (convex_ball _ _).isConnected ⟨c, mem_ball_self (lt_min hε hρ)⟩

/-- **The realization sandwich.** For `c ∈ S` and a budget with linear loss, an open connected
neighbourhood basis at `c` gives a realization, and a realization gives local connectivity of `S` at
`c` in the weak sense. Lemma T at `c` is therefore pointwise local connectivity of `M` at `c`. -/
theorem realization_sandwich {S : Set ℂ} {c : ℂ} (hc : c ∈ S) {b : ReturnBudget}
    (hb : b.LinearLossControl) :
    ((∀ ε : ℝ, 0 < ε → ∃ U : Set ℂ, IsOpen U ∧ c ∈ U ∧ IsConnected (U ∩ S) ∧ U ⊆ ball c ε) →
        Nonempty (ParameterRealization S c b)) ∧
      (Nonempty (ParameterRealization S c b) → LocallyConnectedAtSet S ⟨c, hc⟩) :=
  ⟨fun h => nonempty_parameterRealization_of_openBasis h b,
    fun ⟨D⟩ => D.locallyConnectedAt hc hb⟩

end

end MLC.Research
