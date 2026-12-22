import Mlc.Research.TipWakes
import Mlc.Foundations.FDynPointSide

/-!
# The wakes around the tip shrink: `M` is locally connected at `-2`

Let `W_n` be the wakes of `exists_tipWakes` (the parameter rays `θ_n`, `1 - θ_n`, landing at the real `x_n`).

* `mem_wake_of_mem_closure_succ`: `M ∩ closure W_{n+1} ⊆ W_n`, so `K = ⋂ M ∩ closure W_n` is a compact connected set
  containing `-2` that lies in every `W_n`.
* `eq_neg_two_of_sideIn` (rigidity): if the rays `1/3`, `2/3` land together at a repelling fixed point and `c ∈ M` is on
  the side `(θ_n, 1 - θ_n)` for every `n ≥ 2`, then `c = -2`. Indeed `-f^k(c)` is on the side `(1/3, 2/3)` for all
  `k ≥ 1` (`ptSide_iterate`), so `f(c) = β` (`eq_neg_beta_of_ptSide`), `c = -β` and `c² + 2c = 0`.
* So `K ∖ {-2}` lies in the countable union of the finite exceptional sets `Z_n`; a countable connected set is a point,
  hence `K = {-2}` (`exists_tipWakes_shrink`), and **`M` is locally connected at `-2`** in the weak sense (connected im
  kleinen, `locallyConnectedAt_neg_two`).
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

/-! ## Rigidity: the only parameter on the side of `1/2` at every level -/

/-- If `p` is on the side of level `m + 1`, its image under `m` iterates of `-f` is on the side of level `1`. -/
theorem ptSide_iterate {c z : ℂ} (hc : c ∈ MandelbrotSet) (h : ThirdsAt c z) {w : ℕ → ℂ}
    (hw₁ : ∀ n, 2 ≤ n → Tendsto (extRay (psiU c) (thetaN n)) (𝓝[>] 0) (𝓝 (w n)))
    (hw₂ : ∀ n, 2 ≤ n → Tendsto (extRay (psiU c) (1 - thetaN n)) (𝓝[>] 0) (𝓝 (w n))) (m : ℕ) :
    ∀ p, PtSide (psiU c) (thetaN (m + 2)) (1 - thetaN (m + 2)) (w (m + 2)) p →
      PtSide (psiU c) (1 / 3) (2 / 3) z ((fun x : ℂ => -fc c x)^[m + 1] p) := by
  have hψ := isInvBottcher_psiU hc
  have step : ∀ n w' p, 2 ≤ n + 1 → Tendsto (extRay (psiU c) (thetaN n)) (𝓝[>] 0) (𝓝 w') →
      PtSide (psiU c) (thetaN (n + 1)) (1 - thetaN (n + 1)) (w (n + 1)) p →
      PtSide (psiU c) (thetaN n) (1 - thetaN n) w' (-fc c p) := by
    intro n w' p hn hw' hp
    obtain ⟨h1, -⟩ := thetaN_bounds hn
    have := PtSide.neg_fc hψ hc (θ := thetaN (n + 1)) (by linarith) (hw₁ _ hn) (hw₂ _ hn) (w' := w')
      (by rwa [(two_mul_thetaN_sub n).1]) hp
    rwa [(two_mul_thetaN_sub n).1, (two_mul_thetaN_sub n).2] at this
  induction m with
  | zero =>
    intro p hp
    have := step 1 z p le_rfl (by rw [thetaN_one]; exact tendsto_extRay_of_dynRay h.1) hp
    rwa [thetaN_one, show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num] at this
  | succ m ih =>
    intro p hp
    rw [Function.iterate_succ_apply]
    exact ih _ (step (m + 2) _ p (by omega) (hw₁ _ (by omega)) hp)

/-- **Rigidity at the tip.** If `c ∈ M`, the rays `1/3`, `2/3` land together at a repelling fixed point, and `c` is on the
side `(θ_n, 1 - θ_n)` of the pair of rays `θ_n`, `1 - θ_n` for every `n ≥ 2`, then `c = -2`. -/
theorem eq_neg_two_of_sideIn {c z : ℂ} (hc : c ∈ MandelbrotSet) (h : ThirdsAt c z)
    (hS : ∀ n, 2 ≤ n → SideIn (thetaN n) (1 - thetaN n) (thetaN n) (1 - thetaN n) c) : c = -2 := by
  have hψ := isInvBottcher_psiU hc
  have h₁ := tendsto_extRay_of_dynRay h.1
  have h₂ := tendsto_extRay_of_dynRay h.2.1
  have hfz := h.2.2.1
  have hcK : c ∈ K c := by
    have := fc_mem_K_iff.2 (zero_mem_K hc)
    simpa [fc] using this
  -- `-f^k(c)` is on the side of `1/2`
  have hS' : ∀ n, 2 ≤ n → ∃ w, Tendsto (extRay (psiU c) (thetaN n)) (𝓝[>] 0) (𝓝 w) ∧
      Tendsto (extRay (psiU c) (1 - thetaN n)) (𝓝[>] 0) (𝓝 w) ∧
      PtSide (psiU c) (thetaN n) (1 - thetaN n) w c := fun n hn => by
    obtain ⟨w, φ, s, hw₁, hw₂, hs, hφ1, hφ2, hJ⟩ := hS n hn
    exact ⟨w, tendsto_extRay_of_dynRay hw₁, tendsto_extRay_of_dynRay hw₂, φ, s, hs, hφ1, hφ2, hJ⟩
  choose! w hw₁ hw₂ hwS using hS'
  have horb : ∀ k, PtSide (psiU c) (1 / 3) (2 / 3) z ((fun x : ℂ => -fc c x)^[k] (-fc c c)) := fun k => by
    have := ptSide_iterate hc h hw₁ hw₂ k c (hwS (k + 2) (by omega))
    rwa [Function.iterate_succ_apply] at this
  -- `z ≠ 0`, and `c ≠ 1/4`
  have hrep := h.2.2.2
  have hz0 : z ≠ 0 := by
    intro hz
    rw [(MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c z 2).2 ⟨0, by norm_num, by simpa using hz⟩] at hrep
    norm_num at hrep
  have hquarter : c ≠ 1 / 4 := by
    intro e
    have hz : z = 1 / 2 := by
      rw [e, fc_eq] at hfz
      have : (z - 1 / 2) ^ 2 = 0 := by linear_combination hfz
      linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 this
    have hd : HasDerivAt (fc c) (2 * z) z := by
      have : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * z) z := by
        simpa using (hasDerivAt_pow 2 z).add_const c
      exact this
    have hd2 : HasDerivAt (fc c)^[2] (2 * z * (2 * z)) z := by
      have h2 : HasDerivAt (fc c) (2 * z) (fc c z) := by rw [hfz]; exact hd
      exact h2.comp z hd
    rw [hd2.deriv, hz] at hrep
    norm_num at hrep
  -- the ray `0`
  obtain ⟨β, hβ, hfβ, hβrep⟩ := landing_repelling_of_not_parabolic hc le_rfl (ϑ := 0) (m := 0) (by simp)
    (by rintro ⟨v, hv, hd⟩; exact hquarter (parabolic_one_cases hv hd).1)
  rw [deriv_iterate_one_fc] at hβrep
  have hfβ' : fc c β = β := hfβ
  have hcβ : -fc c c = -β := eq_neg_beta_of_ptSide hψ hc h₁ h₂ hfz hz0 (tendsto_extRay_of_dynRay hβ) hfβ'
    hβrep (by rw [← fc_mem_K_iff, fc_neg]; exact fc_mem_K_iff.2 (fc_mem_K_iff.2 hcK)) horb
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h0 := horb 0
    have e : (fun x : ℂ => -fc 0 x)^[0] (-fc 0 0) = 0 := by simp [fc]
    rw [e] at h0
    exact PtSide.not_neg hψ hc h₁ h₂ h0 (by rwa [neg_zero])
  have hcc : fc c c = fc c β := by rw [hfβ']; exact neg_inj.1 hcβ
  rw [fc_eq] at hfβ'
  rcases fc_eq_fc_iff.1 hcc with e | e
  · refine absurd ?_ hc0
    rw [← e] at hfβ'
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linear_combination hfβ')
  · have e' : β = -c := by rw [e, neg_neg]
    rw [e'] at hfβ'
    have : c * (c + 2) = 0 := by linear_combination hfβ'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hc0
    · linear_combination h

/-! ## The intersection of the closed limbs -/

/-- The closed limb of level `n + 1` lies in the open wake of level `n`. -/
theorem mem_wake_of_mem_closure_succ {W' : Set ℂ} {n : ℕ} {x y : ℂ} (hn : 2 ≤ n) (h : TipWake W' n x)
    (h' : TipWake W' (n + 1) y) (hW' : ∀ c ∈ MandelbrotSet, c ∈ closure W' → ∃ z, ThirdsAt c z)
    (hsub : wake (thetaN (n + 1)) (1 - thetaN (n + 1)) y ⊆ wake (thetaN n) (1 - thetaN n) x) {c : ℂ}
    (hc : c ∈ MandelbrotSet) (hcW : c ∈ closure (wake (thetaN (n + 1)) (1 - thetaN (n + 1)) y)) :
    c ∈ wake (thetaN n) (1 - thetaN n) x := by
  by_cases hcW' : c ∈ wake (thetaN (n + 1)) (1 - thetaN (n + 1)) y
  · exact hsub hcW'
  have hfr : c ∈ frontier (wake (thetaN (n + 1)) (1 - thetaN (n + 1)) y) :=
    ⟨hcW, by rwa [(isOpen_wake h'.land₁ h'.land₂).interior_eq]⟩
  rcases frontier_wake_subset h'.land₁ h'.land₂ hfr with rfl | ⟨r, hr, e | e⟩
  · obtain ⟨h1, h2⟩ := thetaN_bounds hn
    obtain ⟨-, h2'⟩ := thetaN_bounds (show 2 ≤ n + 1 by omega)
    obtain ⟨z, hz⟩ := hW' x (mem_mandelbrot_of_tendsto h.land₁) (closure_mono h.sub (h.mem_closure hn))
    refine mem_wake_of_tendsto h.land₁ h.land₂ (by linarith) (by linarith)
      ⟨thetaN_lt_succ n, by linarith⟩ h'.land₁ ?_
    rintro rfl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact landing_succ_ne hz m h.land₁ h'.land₁
  · exact (paraRay_mem hr (e ▸ hc)).elim
  · exact (paraRay_mem hr (e ▸ hc)).elim

/-- **The wakes around the tip shrink to `-2`.** The parameter rays `θ_n`, `1 - θ_n` land together at the real points
`x_n`, `n ≥ 2`; every wake `W_n` contains `-2`; and the closed limbs `M ∩ closure W_n` shrink to `-2`. -/
theorem exists_tipWakes_shrink : ∃ x : ℕ → ℂ,
    (∀ n, 2 ≤ n → TipWake (wake (thetaN 2) (1 - thetaN 2) (x 2)) n (x n)) ∧
    (∀ n, 2 ≤ n → (-2 : ℂ) ∈ wake (thetaN n) (1 - thetaN n) (x n)) ∧
    ∀ ε > 0, ∃ n, 2 ≤ n ∧
      MandelbrotSet ∩ closure (wake (thetaN n) (1 - thetaN n) (x n)) ⊆ ball (-2) ε := by
  obtain ⟨x, hx, hsub, hT⟩ := exists_tipWakes
  have hM2 : (-2 : ℂ) ∈ MandelbrotSet := MLC.Research.neg_two_mem_mandelbrot
  set L : ℕ → Set ℂ := fun j =>
    MandelbrotSet ∩ closure (wake (thetaN (j + 2)) (1 - thetaN (j + 2)) (x (j + 2))) with hL
  have hstep : ∀ j, L (j + 1) ⊆ wake (thetaN (j + 2)) (1 - thetaN (j + 2)) (x (j + 2)) := fun j c hc =>
    mem_wake_of_mem_closure_succ (by omega) (hx _ (by omega)) (hx _ (by omega)) hT (hsub _ (by omega))
      hc.1 hc.2
  have hanti : Antitone L := antitone_nat_of_succ_le fun j =>
    inter_subset_inter_right _ (closure_mono (hsub _ (by omega)))
  have hLc : ∀ j, IsCompact (L j) := fun j => isCompact_mandelbrot.inter_right isClosed_closure
  have h2L : ∀ j, (-2 : ℂ) ∈ L j := fun j => by
    obtain ⟨h1, h2⟩ := thetaN_bounds (show 2 ≤ j + 2 by omega)
    exact ⟨hM2, neg_two_mem_closure_wake (hx _ (by omega)).land₁ h2 (by linarith) (by linarith)⟩
  have hconn : IsPreconnected (⋂ j, L j) := isPreconnected_iInter_antitone hanti hLc fun j =>
    isPreconnected_mandelbrot_inter_closure_wake (hx _ (by omega)).land₁ (hx _ (by omega)).land₂
  -- off the exceptional parameters the intersection is `-2`
  have hcount : (⋂ j, L j).Countable := by
    refine ((countable_singleton (-2 : ℂ)).union
      (countable_iUnion fun n => (finite_misiurewiczTail n).countable)).mono ?_
    intro c hc
    rw [mem_iInter] at hc
    by_cases hZ : c ∈ ⋃ n, misiurewiczTail n
    · exact Or.inr hZ
    · left
      rw [mem_iUnion, not_exists] at hZ
      obtain ⟨z, hz⟩ := hT c (hc 0).1 (hc 0).2
      refine eq_neg_two_of_sideIn (hc 0).1 hz fun n hn => ?_
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
      exact (hx _ hn).side c (hc 0).1 (hstep j (hc (j + 1))) (hZ _)
  have hsing : ∀ c ∈ ⋂ j, L j, c = -2 := fun c hc =>
    hcount.isTotallyDisconnected _ Subset.rfl hconn hc (mem_iInter.2 h2L)
  refine ⟨x, hx, fun n hn => ?_, fun ε hε => ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
    exact hstep j (h2L (j + 1))
  · obtain ⟨j, hj⟩ := exists_subset_nhds_of_isCompact (directed_of_isDirected_le fun _ _ h => hanti h) hLc
      (isOpen_ball.mem_nhdsSet.2 fun c hc => by rw [hsing c hc]; exact mem_ball_self hε)
    exact ⟨j + 2, by omega, hj⟩

/-- **The Mandelbrot set is locally connected at the tip `-2`**, in the weak sense (connected im kleinen): every
neighbourhood of `-2` in `M` contains a connected neighbourhood. -/
theorem locallyConnectedAt_neg_two :
    MLC.Research.LocallyConnectedAtSet MandelbrotSet ⟨-2, MLC.Research.neg_two_mem_mandelbrot⟩ := by
  obtain ⟨x, hx, h2, hs⟩ := exists_tipWakes_shrink
  refine locallyConnectedAt_of_shrinking_wakes _ (fun j => thetaN (j + 2)) (fun j => 1 - thetaN (j + 2))
    (fun j => x (j + 2)) (fun j => (hx _ (by omega)).land₁) (fun j => (hx _ (by omega)).land₂)
    (fun j => h2 _ (by omega)) fun ε hε => ?_
  obtain ⟨n, hn, h⟩ := hs ε hε
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  exact ⟨j, h⟩

end

end MLC.Quadratic
