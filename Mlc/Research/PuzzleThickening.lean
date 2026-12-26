import Mlc.Foundations.FThickening
import Mlc.Research.GraphWeight
import Mlc.Research.PieceClosure
import Mlc.Research.RenormalizationPeriod

/-!
# Every puzzle period is a renormalization period

Let `q` be the time of the first return of the critical pieces of all depths, for a finite graph of periodic rays of `f_c`, `c ∈ M`, at repelling points, at
least two at every point (`PuzzlePeriod c q`).

* `exists_thickening_in`: the domains `V` that belong to it can be taken near the closure of a critical piece of any large depth.
* **`PuzzlePeriod.thickening`**, **`PuzzlePeriod.renormPeriod`**: then `f_c^q` has a quadratic-like restriction with `0` in its filled Julia set.
* **`nonempty_parameterRealization_of_renormPeriods_le`**: Lemma T holds at every `c ∈ M` for which the periods of the quadratic-like restrictions of the
  iterates of `f_c` with `0` in the filled Julia set are bounded. There is no other hypothesis: this is the theorem of Yoccoz in the parameter plane for the
  parameters that are only finitely often renormalizable, in this sense.

The proof. For a large `n` the points `f_c^j(0)`, `0 < j < q`, are not in the closure of `P_n(0)`, and `f_c^q` maps `P_{n+q}(0)` onto `P_n(0)`. The closure of
`P_{n+q}(0)` is open in the preimage of the closure of `P_n(0)` (`eventually_mem_closure_piece`), the complement of the closure of `P_n(0)` is connected
(`isPreconnected_compl_closure_piece`), and `f_c^q` expands a weight at the boundary points that the two closures have in common (`exists_weight_iterate`). So
`exists_thick_domain` gives the domain `V`.

Lemma (T) and Theorem (Q) of `docs/plans/finite_renormalization.md`, section 4. The proof has no independent reader.
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {q : ℕ}

/-- **The thickening of a critical piece**, in a given neighbourhood of its closure. Let `q` be the least return time of the critical pieces of all depths, for a
system of periodic rays at repelling points, at least two at every point. For some `n ≥ n₀` every neighbourhood `O` of the closure of `P_n(0)` contains a
domain `V` as in `Thickening`, and the closure of `P_{n+q}(0)` is in the component `U` of the preimage of `V`. -/
theorem exists_thickening_in (hc : c ∈ MandelbrotSet) {k p : ℕ} {σ : Fin k → Fin k} {θ : Fin k → ℝ} {A : Fin k → ℂ} {ρ : ℝ} (hq1 : 1 ≤ q) (hk : 1 ≤ k)
    (hp : 1 ≤ p) (hρ : 0 < ρ) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hper : ∀ i, σ^[p] i = i) (hl : ∀ i, Lands c (θ i) (A i))
    (hrep : ∀ i, 1 < ‖deriv ((fc c)^[p]) (A i)‖) (htwo : ∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k)
    (hall : ∀ N, (fc c)^[q] 0 ∈ famPiece (sysGraph σ θ) ρ N c 0) (hmin : ∀ j, 1 ≤ j → j < q → ∃ N, (fc c)^[j] 0 ∉ famPiece (sysGraph σ θ) ρ N c 0) (n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ ∀ O, IsOpen O → closure (famPiece (sysGraph σ θ) ρ n c 0) ⊆ O → ∃ V : Set ℂ, IsOpen V ∧ IsSimplyConnected V ∧ Bornology.IsBounded V ∧ V ⊆ O ∧
      (∀ j, 0 < j → j < q → (fc c)^[j] 0 ∉ V) ∧ closure (connectedComponentIn ((fc c)^[q] ⁻¹' V) 0) ⊆ V ∧
      (∀ i, (fc c)^[q * i] 0 ∈ connectedComponentIn ((fc c)^[q] ⁻¹' V) 0) ∧
      closure (famPiece (sysGraph σ θ) ρ (n + q) c 0) ⊆ connectedComponentIn ((fc c)^[q] ⁻¹' V) 0 := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h₀ := exists_raySystem hc hθ hl hp hrep
  set B := h₀.base hρ with hB
  have hall : ∀ N, (fc c)^[q] 0 ∈ B.piece N 0 := hall
  have hmin : ∀ j, 1 ≤ j → j < q → ∃ N, (fc c)^[j] 0 ∉ B.piece N 0 := hmin
  have h0 : ∀ N, (0 : ℂ) ∈ B.domain N := fun N => connectedComponentIn_nonempty_iff.1 ⟨_, hall N⟩
  obtain ⟨W, Y, F, hcW, -⟩ := h₀.exists_innerFamily (l := 0) hc hθ hp hper hl (fun i _ => hrep i) (fun i _ => (htwo i).imp fun j hj => ⟨hper j, hj⟩)
    (h₀.saturated_of_periodic hp hper) hρ h0
  have hG0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)
  have hGc := continuous_green_function c
  have hdom : ∀ n z, z ∈ B.domain n ↔ green_function c z < ρ / 2 ^ n ∧ (fc c)^[n] z ∉ sysGraph σ θ c := fun n z => mem_famDom_iff (Γ := sysGraph σ θ)
  -- the critical orbit is off the graph, so the points over the graph are not critical
  have horb : ∀ i, (fc c)^[i] 0 ∉ sysGraph σ θ c := fun i => ((hdom i 0).1 (h0 i)).2
  have hinv : ∀ m, ∀ y ∈ sysGraph σ θ c, (fc c)^[m] y ∈ sysGraph σ θ c := fun m y hy => by
    induction m with
    | zero => exact hy
    | succ m ih => rw [Function.iterate_succ_apply']; exact B.inv _ ih
  have hcrit : ∀ m x, (fc c)^[m] x ∈ sysGraph σ θ c → ∀ i, (fc c)^[i] x ≠ 0 := fun m x hx i hi => by
    rcases le_total i m with h | h
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [add_comm, Function.iterate_add_apply, hi] at hx
      exact horb r hx
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
      have h1 := hinv r _ hx
      rw [← Function.iterate_add_apply, add_comm, hi] at h1
      exact horb 0 h1
  -- the depth
  obtain ⟨n, hn₀, hn⟩ : ∃ n, n₀ ≤ n ∧ ∀ j, 1 ≤ j → j < q → (fc c)^[j] 0 ∉ B.piece n 0 := by
    choose! N hN using hmin
    exact ⟨max n₀ ((Finset.range q).sup N), le_max_left _ _, fun j h1 h2 h3 =>
      hN j h1 h2 (B.piece_anti ((Finset.le_sup (Finset.mem_range.2 h2)).trans (le_max_right _ _)) (h0 _) h3)⟩
  have hinner : ∀ z ∈ closure (B.piece n 0), z ∈ B.domain n → z ∈ B.piece n 0 := fun z hz hzD => by
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ (B.isOpen_piece n z) (B.mem_piece_self hzD)
    rw [← B.piece_eq_of_mem hw', B.piece_eq_of_mem hw]; exact B.mem_piece_self hzD
  have hcl : ∀ m, ∀ z ∈ closure (B.piece m 0), green_function c z ≤ ρ / 2 ^ m := fun m z hz =>
    closure_minimal (t := {z | green_function c z ≤ ρ / 2 ^ m}) (fun w hw => ((hdom m w).1 (B.piece_subset_domain _ _ hw)).1.le)
      (isClosed_le hGc continuous_const) hz
  have hcpt : ∀ m, IsCompact (closure (B.piece m 0)) := fun m => (isCompact_closedBall (0 : ℂ) _).of_isClosed_subset isClosed_closure fun z hz => by
    rw [mem_closedBall_zero_iff]; exact norm_le_of_green_le c (hcl m z hz)
  -- the weight
  obtain ⟨ν, hν, hpos, hexp⟩ := h₀.exists_weight_iterate hq1 n ρ (hcrit n)
  have hsub : closure (B.piece (n + q) 0) ⊆ closure (B.piece n 0) := closure_mono (B.piece_anti (Nat.le_add_right n q) (h0 _))
  have hzE : (0 : ℂ) ∈ closure (B.piece (n + q) 0) := subset_closure (B.mem_piece_self (h0 _))
  -- the points that `V` must not contain
  set Z : Set ℂ := (fun j => (fc c)^[j] 0) '' {j | 1 ≤ j ∧ j < q} with hZ
  have hZf : Z.Finite := Set.Finite.image _ ((Set.finite_lt_nat q).subset fun j (hj : 1 ≤ j ∧ j < q) => hj.2)
  have hQZ : closure (B.piece n 0) ⊆ Zᶜ := by
    rintro z hz ⟨j, ⟨h1, h2⟩, rfl⟩
    exact hn j h1 h2 (hinner _ hz (PuzzleBase.iterate_mem_domain (h0 _)))
  -- `f^q` expands the weight at the common boundary points
  have hexpand : ∀ x ∈ closure (B.piece (n + q) 0), x ∈ interior (closure (B.piece n 0)) ∨
      ∃ a, a ≠ 0 ∧ HasStrictDerivAt (fc c)^[q] a x ∧ ν ((fc c)^[q] x) < ‖a‖ * ν x := by
    intro x hx
    by_cases hxD : x ∈ B.domain n
    · exact Or.inl (interior_maximal subset_closure (B.isOpen_piece n 0) (hinner x (hsub hx) hxD))
    · have h1 := hcl _ x hx
      have h2 : 2 ^ q * green_function c x ≤ ρ / 2 ^ n := by
        calc 2 ^ q * green_function c x ≤ 2 ^ q * (ρ / 2 ^ (n + q)) := by gcongr
          _ = ρ / 2 ^ n := by rw [pow_add]; field_simp
      have h3 : (fc c)^[n] x ∈ sysGraph σ θ c := by
        by_contra h3
        refine hxD ((hdom n x).2 ⟨h1.trans_lt ?_, h3⟩)
        exact div_lt_div_of_pos_left hρ (by positivity) (pow_lt_pow_right₀ one_lt_two (by omega))
      have hdiff : Differentiable ℂ (fc c)^[q] := ((differentiable_id.pow 2).add_const c).iterate _
      refine Or.inr ⟨deriv (fc c)^[q] x, fun e => ?_, (hdiff.analyticAt x).hasStrictDerivAt, hexp x h3 h2⟩
      obtain ⟨i, -, hi⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 e
      exact hcrit n x h3 i hi
  have hconn : IsConnected (B.piece n 0) := ⟨⟨0, B.mem_piece_self (h0 n)⟩, isPreconnected_connectedComponentIn⟩
  refine ⟨n, hn₀, fun O hO hQO => ?_⟩
  have hQO : closure (B.piece n 0) ⊆ O := hQO
  obtain ⟨V, hVo, hVs, hVb, hQV, hVZ, hcV⟩ := MLC.Foundations.Thick.exists_thick_domain (F := (fc c)^[q]) (continuous_iterate_fc c q) (hcpt n)
    hconn.closure
    (h₀.isPreconnected_compl_closure_piece F hcW hc hρ n 0) (hcpt (n + q)) hsub
    (fun x hx => h₀.eventually_mem_closure_piece hc hρ htwo h0 (hall n) (hcrit (n + q)) hx) hν hpos hexpand (hO.inter hZf.isClosed.isOpen_compl) (subset_inter hQO hQZ) hzE
    (subset_closure (hall n))
  -- the critical orbit stays in the component
  have hret : ∀ i N, (fc c)^[q * i] 0 ∈ B.piece N 0 := fun i => by
    induction i with
    | zero => exact fun N => B.mem_piece_self (h0 N)
    | succ i ih =>
      intro N
      have h1 := mem_image_of_mem ((fc c)^[q]) (ih (N + q))
      rw [B.image_piece_iterate_le (Nat.le_add_left q N) (h0 _), Nat.add_sub_cancel, B.piece_eq_of_mem (hall N), ← Function.iterate_add_apply] at h1
      rwa [Nat.mul_succ, add_comm]
  have hPU : closure (B.piece (n + q) 0) ⊆ connectedComponentIn ((fc c)^[q] ⁻¹' V) 0 := by
    refine (isPreconnected_connectedComponentIn (x := (0 : ℂ)) (F := B.domain (n + q))).closure.subset_connectedComponentIn hzE fun z hz => hQV ?_
    have h1 : (fc c)^[q] z ∈ closure ((fc c)^[q] '' B.piece (n + q) 0) := image_closure_subset_closure_image (continuous_iterate_fc c q) ⟨z, hz, rfl⟩
    rwa [B.image_piece_iterate_le (Nat.le_add_left q n) (h0 _), Nat.add_sub_cancel, B.piece_eq_of_mem (hall n)] at h1
  exact ⟨V, hVo, hVs, hVb, hVZ.trans inter_subset_left, fun j h1 h2 h3 => (hVZ h3).2 ⟨j, ⟨h1, h2⟩, rfl⟩, hcV,
    fun i => hPU (subset_closure (hret i _)), hPU⟩

/-- **Every puzzle period has a thickening.** -/
theorem PuzzlePeriod.thickening (hc : c ∈ MandelbrotSet) (hq : PuzzlePeriod c q) : Thickening c q := by
  obtain ⟨hq1, k, σ, θ, A, p, ρ, hk, hp, hρ, hθ, hper, hl, hrep, htwo, hall, hmin⟩ := hq
  obtain ⟨n, -, h⟩ := exists_thickening_in hc hq1 hk hp hρ hθ hper hl hrep htwo hall hmin 0
  obtain ⟨V, h1, h2, h3, -, h5, h6, h7, -⟩ := h univ isOpen_univ (subset_univ _)
  exact ⟨hq1, V, h1, h2, h3, h5, h6, h7⟩

/-- **Every puzzle period is a renormalization period.** -/
theorem PuzzlePeriod.renormPeriod (hc : c ∈ MandelbrotSet) (hq : PuzzlePeriod c q) : RenormPeriod c q := (hq.thickening hc).renormPeriod

/-- **Lemma T at every `c ∈ M` that is only finitely often renormalizable**: the periods of the quadratic-like restrictions of the iterates of `f_c` with `0` in
the filled Julia set are bounded. There is no other hypothesis. -/
theorem nonempty_parameterRealization_of_renormPeriods_le (hc : c ∈ MandelbrotSet) {D : ℕ} (hD : ∀ q, RenormPeriod c q → q ≤ D)
    (bud : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) :=
  nonempty_parameterRealization_of_puzzlePeriods_le hc (fun q hq => hD q (hq.renormPeriod hc)) bud

end

end MLC.Quadratic
