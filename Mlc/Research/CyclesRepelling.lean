import Mlc.Foundations.FDynSelfMap
import Mlc.Foundations.FRiemInverse
import Mlc.Research.BoundarySplit
import Mlc.Research.CyclePortrait
import Mlc.Research.PrimitiveCycle
import Mlc.Research.RaySystemTheorem
import Mlc.Research.YoccozReal

/-!
# The hypotheses of the theorem of Yoccoz exclude the cycles that are not repelling

Consider the puzzle of an `InnerFamily`, or only of a `GraphFamily`, at `c`, and let the points of the graph in `K_c` be on repelling cycles, at once or after
`l` steps.

* **`GraphFamily.allCyclesRepelling`**: if the critical point is in all the domains and no `f^j(0)`, `j ≥ 1`, is in all the pieces `P_n(0)`, then **every
  cycle of `f_c` is repelling**.
* **`YoccozParam.allCyclesRepelling`**, **`allCyclesRepelling_of_rays`**: the same for the hypotheses of the theorem for the rays at a fixed point and of
  the theorem for the rays at repelling cycles. So these parameters have no indifferent cycle (`AllCyclesRepelling.not_hasIndifferentCycle`).

The condition that the critical orbit is not trapped is not used.

The proof. A cycle that meets the graph is repelling. Let the cycle of `z`, `f^N(z) = z`, miss the graph. If `P_n(z)` contains `0` for all `n`, then
`f^N(0) ∈ P_n(z) = P_n(0)` for all `n`, against the hypothesis. So `f^N` maps some `P_{n+N}(z)` one-to-one onto `D = P_n(z) ⊇ P_{n+N}(z)`, and the inverse
`g` maps `D` into itself. If `|(f^N)'(z)| ≤ 1`, then `|g'(z)| ≥ 1`, and some iterates `g^m`, `m ≥ 1`, converge to the identity on `D`
(`exists_iterates_tendsto_id`). But the Green function is at least halved by `g`, so it is `0` on `D`; and `D` has points off `K_c`.

That all cycles are repelling in the theorem of Yoccoz is classical; there it is a hypothesis or follows from the theorem on the critical tableau.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {W : Set ℂ} {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop} {c : ℂ} {ρ : ℝ}

/-- Every cycle of `f_c` is repelling. -/
def AllCyclesRepelling (c : ℂ) : Prop := ∀ N, 1 ≤ N → ∀ z, (fc c)^[N] z = z → 1 < ‖deriv ((fc c)^[N]) z‖

lemma AllCyclesRepelling.not_hasIndifferentCycle (h : AllCyclesRepelling c) : ¬ MLC.Research.HasIndifferentCycle c := by
  rintro ⟨n, hn, z, hz, h1⟩
  exact (h n hn z hz).ne' h1

/-- A periodic point is in `K_c`. -/
lemma mem_K_of_periodic {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : (fc c)^[N] z = z) : green_function c z = 0 := by
  have h1 := green_iterate c N z
  rw [hz] at h1
  have h2 : (2 : ℝ) ≤ 2 ^ N := le_self_pow₀ (by norm_num) (by omega)
  nlinarith [green_function_nonneg c z]

/-- If a point of a cycle is on a repelling cycle, for another period, the cycle is repelling. -/
lemma one_lt_norm_deriv_of_iterate {N q i : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : (fc c)^[N] z = z) (hq : (fc c)^[q] ((fc c)^[i] z) = (fc c)^[i] z)
    (h1 : 1 < ‖deriv ((fc c)^[q]) ((fc c)^[i] z)‖) : 1 < ‖deriv ((fc c)^[N]) z‖ := by
  set w := (fc c)^[i] z with hw
  have hwN : (fc c)^[N] w = w := by rw [hw, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hz]
  have e : deriv ((fc c)^[N]) w ^ q = deriv ((fc c)^[q]) w ^ N := by
    rw [← norm_deriv_iterate_mul hwN, ← norm_deriv_iterate_mul hq, mul_comm]
  have h2 : 1 < ‖deriv ((fc c)^[N]) w‖ := by
    by_contra h
    push Not at h
    have h3 : ‖deriv ((fc c)^[N]) w‖ ^ q ≤ 1 := pow_le_one₀ (norm_nonneg _) h
    rw [← norm_pow, e, norm_pow] at h3
    exact absurd (one_lt_pow₀ h1 (by omega)) (not_lt.2 h3)
  -- `z` is an iterate of `w`
  have hd : deriv ((fc c)^[N]) w ≠ 0 := fun h => by rw [h, norm_zero] at h2; linarith
  obtain ⟨j, hj⟩ : ∃ j, (fc c)^[j] w = z := ⟨N * i - i, by
    rw [hw, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left i hN), Function.iterate_mul, Function.iterate_fixed hz]⟩
  rw [← hj, deriv_iterate_cycle hN hwN hd]
  exact h2

namespace GraphFamily

/-- `f^k` is injective on the piece of depth `n + k`, if no piece on the way contains the critical point. -/
lemma injOn_iterate_piece (F : GraphFamily W Γ Θ) (hc : c ∈ W) (hρ : 0 < ρ) (hcn : ∀ n, (c, c) ∈ famDom Γ ρ n) {n : ℕ} (k : ℕ) {x : ℂ}
    (hx : x ∈ (F.base hc hρ).domain (n + k)) (h0 : ∀ i < k, (0 : ℂ) ∉ (F.base hc hρ).piece (n + k - i) ((fc c)^[i] x)) :
    InjOn ((fc c)^[k]) ((F.base hc hρ).piece (n + k) x) := by
  induction k generalizing x with
  | zero => exact injOn_id _
  | succ k ih =>
    set B := F.base hc hρ
    have hx' : x ∈ B.domain (n + k + 1) := hx
    have h1 : InjOn (fc c) (B.piece (n + k + 1) x) := F.injOn_piece hc hρ (hcn _) (h0 0 (Nat.succ_pos k))
    have h2 : InjOn ((fc c)^[k]) (B.piece (n + k) (fc c x)) := by
      refine ih (by rwa [B.domain_succ] at hx') fun i hi => ?_
      have := h0 (i + 1) (by omega)
      rwa [show n + (k + 1) - (i + 1) = n + k - i by omega, Function.iterate_succ_apply] at this
    rw [Function.iterate_succ]
    exact h2.comp h1 fun w hw => by rw [← B.image_piece_succ hx']; exact mem_image_of_mem _ hw

/-- **A piece has points off `K_c`.** -/
lemma exists_green_pos (F : GraphFamily W Γ Θ) (hc : c ∈ W) (hρ : 0 < ρ) (h0 : green_function c 0 < ρ) {n : ℕ} {x : ℂ}
    (hx : x ∈ (F.base hc hρ).domain n) : ∃ w ∈ (F.base hc hρ).piece n x, 0 < green_function c w := by
  set B := F.base hc hρ
  obtain ⟨φ, s, hs, -, -, hmem⟩ := F.point c hc ρ hρ h0 ((fc c)^[n] x) (show (c, (fc c)^[n] x) ∈ famDom Γ ρ 0 from hx)
  have hmem' : dynRay c φ s ∈ B.piece 0 ((fc c)^[n] x) := hmem
  rw [← B.image_piece_iterate hx] at hmem'
  obtain ⟨w, hw, e⟩ := hmem'
  refine ⟨w, hw, ?_⟩
  have h1 := green_iterate c n w
  rw [e, green_dynRay hs] at h1
  have h2 : 0 < Real.log s := Real.log_pos (lt_of_le_of_lt (Real.one_le_exp (green_function_nonneg c 0)) hs)
  rw [h1] at h2
  exact pos_of_mul_pos_right h2 (by positivity)

/-- **Every cycle is repelling.** Let the points of the graph in `K_c` be on repelling cycles after `l` steps, let the critical point be in all the
domains, and let no `f^j(0)`, `j ≥ 1`, be in all the pieces `P_n(0)`. -/
theorem allCyclesRepelling (F : GraphFamily W Γ Θ) (hc : c ∈ W) (hρ : 0 < ρ) {q l : ℕ}
    (hrep : ∀ z ∈ Γ c, green_function c z = 0 → (fc c)^[q] ((fc c)^[l] z) = (fc c)^[l] z ∧ 1 < ‖deriv ((fc c)^[q]) ((fc c)^[l] z)‖)
    (hy : ∀ n, (0 : ℂ) ∈ (F.base hc hρ).domain n) (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (F.base hc hρ).piece n 0) : AllCyclesRepelling c := by
  intro N hN z hz
  set B := F.base hc hρ with hB
  have hGz := mem_K_of_periodic hN hz
  have hG : ∀ i, green_function c ((fc c)^[i] z) = 0 := fun i => by rw [green_iterate, hGz, mul_zero]
  by_cases hmeet : ∃ i, (fc c)^[i] z ∈ Γ c
  · obtain ⟨i, hi⟩ := hmeet
    obtain ⟨h1, h2⟩ := hrep _ hi (hG i)
    rw [← Function.iterate_add_apply (fc c) l i z] at h1 h2
    exact one_lt_norm_deriv_of_iterate hN hz h1 h2
  push Not at hmeet
  have hper : ∀ i, (fc c)^[N] ((fc c)^[i] z) = (fc c)^[i] z := fun i => by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hz]
  have hdom : ∀ n i, (fc c)^[i] z ∈ B.domain n := fun n i =>
    B.mem_domain_of_mem_K ((green_function_eq_zero_iff_mem_K c _).1 (hG i)) (by rw [← Function.iterate_add_apply]; exact hmeet _)
  have himg : ∀ n i, (fc c)^[N] '' B.piece (n + N) ((fc c)^[i] z) = B.piece n ((fc c)^[i] z) := fun n i => by
    rw [B.image_piece_iterate_le (Nat.le_add_left N n) (hdom _ i), Nat.add_sub_cancel, hper]
  have hcn : ∀ n, (c, c) ∈ famDom Γ ρ n := fun n => by
    have h1 := hy (n + 1)
    rw [B.domain_succ, mem_preimage, fc_zero_eq] at h1
    exact h1
  -- no point of the cycle is with `0` in all the pieces
  have hsep : ∀ i, ∃ n, (0 : ℂ) ∉ B.piece n ((fc c)^[i] z) := fun i => by
    by_contra hno
    push Not at hno
    obtain ⟨n, hn⟩ := hfin N hN
    refine hn ?_
    have h1 := mem_image_of_mem ((fc c)^[N]) (hno (n + N))
    rw [himg, ← B.piece_eq_of_mem (hno n)] at h1
    exact h1
  choose ν hν using hsep
  set n₀ := (Finset.range N).sup ν with hn₀
  have h0 : ∀ n, n₀ ≤ n → ∀ i < N, (0 : ℂ) ∉ B.piece n ((fc c)^[i] z) := fun n hn i hi h =>
    hν i (B.piece_anti ((Finset.le_sup (Finset.mem_range.2 hi)).trans hn) (hdom n i) h)
  -- the branch
  set D := B.piece n₀ z with hD
  set V := B.piece (n₀ + N) z with hV
  have hVo : IsOpen V := B.isOpen_piece _ _
  have hVD : V ⊆ D := B.piece_anti (Nat.le_add_right _ _) (hdom _ 0)
  have hinj : InjOn ((fc c)^[N]) V := F.injOn_iterate_piece hc hρ hcn N (hdom _ 0) fun i hi => h0 _ (by omega) i hi
  have hVi : (fc c)^[N] '' V = D := himg n₀ 0
  have hdiff : DifferentiableOn ℂ ((fc c)^[N]) V := (differentiable_iterate_fc c N).differentiableOn
  have hzV : z ∈ V := B.mem_piece_self (hdom _ 0)
  have hzD : z ∈ D := hVD hzV
  set g := Function.invFunOn ((fc c)^[N]) V with hg
  have hgV : ∀ w ∈ D, g w ∈ V := fun w hw => Function.invFunOn_mem (by rwa [← hVi] at hw)
  have hfg : ∀ w ∈ D, (fc c)^[N] (g w) = w := fun w hw => Function.invFunOn_eq (by rwa [← hVi] at hw)
  have hgz : g z = z := by have := hinj.leftInvOn_invFunOn hzV; rwa [hz] at this
  have hgd : DifferentiableOn ℂ g D := by
    have := MLC.Foundations.Riem.differentiableOn_invFunOn hVo hdiff hinj
    rwa [hVi] at this
  have hder : deriv g z = (deriv ((fc c)^[N]) z)⁻¹ := by
    have := (MLC.Foundations.Riem.hasDerivAt_invFunOn hVo hdiff hinj (w := z) (by rw [hVi]; exact hzD)).deriv
    rwa [← hg, hgz] at this
  by_contra hle
  push Not at hle
  have hne := MLC.Foundations.Riem.deriv_ne_zero_of_injOn hVo hdiff hinj hzV
  obtain ⟨m, hm1, hm⟩ := MLC.Foundations.exists_iterates_tendsto_id (B.isOpen_piece _ _) isPreconnected_connectedComponentIn (B.isBounded_piece _ _) hgd
    (fun w hw => hVD (hgV w hw)) hzD hgz (by rw [hder, norm_inv]; exact (one_le_inv₀ (norm_pos_iff.2 hne)).2 hle)
  -- the Green function is halved
  have hhalf : ∀ w ∈ D, green_function c (g w) ≤ green_function c w / 2 := fun w hw => by
    have h1 := green_iterate c N (g w)
    rw [hfg w hw] at h1
    have h2 : (2 : ℝ) ≤ 2 ^ N := le_self_pow₀ (by norm_num) (by omega)
    nlinarith [green_function_nonneg c (g w)]
  have hit : ∀ k, 1 ≤ k → ∀ w ∈ D, green_function c (g^[k] w) ≤ green_function c w / 2 := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact hhalf
    | succ k _ ih =>
      intro w hw
      rw [Function.iterate_succ_apply]
      linarith [ih _ (hVD (hgV w hw)), hhalf w hw, green_function_nonneg c w]
  have h00 : green_function c 0 < ρ := by have := hy 0; rw [B.domain_zero] at this; exact this.1
  obtain ⟨w, hw, hpos⟩ := F.exists_green_pos hc hρ h00 (hdom n₀ 0)
  have := le_of_tendsto' (((continuous_green_function c).tendsto w).comp (hm w hw)) fun k => hit _ (hm1 k) w hw
  linarith

end GraphFamily

/-- **The hypotheses of the theorem of Yoccoz**, for the rays at a fixed point, imply that every cycle is repelling. -/
theorem YoccozParam.allCyclesRepelling (h : YoccozParam c) : AllCyclesRepelling c := by
  obtain ⟨hc, d, q, m, p, ρ, hρ, hp, hm, hΘ, h2, hrep, hy, hfin, -⟩ := h
  obtain ⟨a, b, y, H, hstar, hcW, hB⟩ := exists_alphaPair_base_eq hc d hp hm hΘ h2 hrep hρ hy
  rw [hB] at hy hfin
  refine (H.innerFamily hstar).toGraphFamily.allCyclesRepelling hcW hρ (q := 1) (l := 0) (fun z hz hG0 => ?_) hy hfin
  obtain ⟨E, α, S⟩ := hstar c hcW
  rw [S.graph_eq] at hz
  rcases hz with rfl | ⟨i, s, hs, rfl⟩
  · exact ⟨S.fixed, rep_iterate_fixed le_rfl S.fixed S.rep⟩
  · rw [S.green i hs] at hG0
    exact absurd hG0 (Real.log_pos hs).ne'

/-- **The hypotheses of the theorem for the rays at repelling cycles** imply that every cycle is repelling. -/
theorem allCyclesRepelling_of_rays {I : Type*} [Finite I] {σ : I → I} {θ : I → ℝ} {A : I → ℂ} {p : ℕ} (hc : c ∈ MandelbrotSet)
    (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p) (hper : ∀ i, σ^[p] i = i) (hl : ∀ i, Lands c (θ i) (A i))
    (hrep : ∀ i, 1 < ‖deriv ((fc c)^[p]) (A i)‖) (htwo : ∀ i, ∃ j, A j = A i ∧ ∀ l : ℤ, θ j ≠ θ i + l) (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ ((exists_raySystem hc hθ hl hp hrep).base hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ ((exists_raySystem hc hθ hl hp hrep).base hρ).piece n 0) : AllCyclesRepelling c := by
  have h₀ := exists_raySystem hc hθ hl hp hrep
  have hcA : ∀ i, A i ≠ c := fun i e => by
    have h1 : (fc c)^[1] 0 ∉ sysGraph σ θ c := (hy 1).2
    refine h1 ?_
    rw [h₀.graph_eq]
    exact ⟨i, Or.inl ((fc_zero_eq c).trans e.symm)⟩
  obtain ⟨W, Y, hWo, -, hcW, -, -, -, -, -, hsys⟩ := exists_domain_of_raySystem hc hθ hp hper hl hrep hcA htwo
  have F := raySystemInner hWo hsys (h₀.saturated_of_periodic hp hper)
  refine F.toGraphFamily.allCyclesRepelling hcW hρ (q := p) (l := 0) (fun z hz hG0 => ?_) hy hfin
  rw [h₀.graph_eq] at hz
  obtain ⟨i, rfl | ⟨s, hs, rfl⟩⟩ := hz
  · exact h₀.repelling hp hper i
  · rw [h₀.green i hs] at hG0
    exact absurd hG0 (Real.log_pos hs).ne'

end

end MLC.Quadratic
