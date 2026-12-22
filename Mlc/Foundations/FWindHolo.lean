import Mlc.Foundations.FWindPoly
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The argument principle and Rouché's theorem for holomorphic functions on a disc

Let `f` be analytic on a neighbourhood of the closed disc `D̄ = closedBall c R` (`R > 0`,
`AnalyticOnNhd ℂ f D̄`) without zeros on the circle `|z - c| = R`. Then:

* `argument_principle_disc` (**argument principle**): the winding number of `f ∘ circle` around
  `0` is `∑ᶠ z, divisor f D̄ z`, the number of zeros of `f` in the disc counted with multiplicity
  (Mathlib's `MeromorphicOn.divisor`: the order of `f` at `z`; for analytic `f` it is the order of
  vanishing);
* `rouche_disc` (**Rouché's theorem**): if `|f - g| < |g|` on the circle, `f` and `g` have the
  same number of zeros in the disc, counted with multiplicity.

Proof: Mathlib's `MeromorphicOn.extract_zeros_poles` writes `f = ∏ (z - u)^{n_u} · g` off a
codiscrete set, with `g` analytic and zero-free on `D̄`; the identity theorem upgrades this to an
equality on `D̄` (`windingNumber_of_factor` then computes the winding: each factor contributes
`n_u`, and `g ∘ circle` is null-homotopic in `ℂ ∖ {0}` by shrinking the circle).
-/

open Complex Set Topology Metric Filter
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

/-- The winding number of `t ↦ ∏_u (z_t - u)^{n_u} g(z_t)`, `z_t = c + R e^{2πit}`, with the `u`
in the open disc and `g` continuous and zero-free on the closed disc, is `∑ n_u`. -/
theorem windingNumber_of_factor {c : ℂ} {R : ℝ} (hR : 0 < R) (S : Finset ℂ) (n : ℂ → ℕ)
    (hS : ∀ u ∈ S, ‖u - c‖ < R) {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall c R))
    (hg0 : ∀ z ∈ closedBall c R, g z ≠ 0) (γ : C(𝕀, ℂ))
    (hγ : ∀ t, γ t = (∏ u ∈ S, (circleLoop c R 1 t - u) ^ n u) * g (circleLoop c R 1 t)) :
    windingNumber γ 0 = ∑ u ∈ S, (n u : ℤ) := by
  set e := circleLoop c R 1 with he
  have hloop : e 0 = e 1 := by rw [he, circleLoop_zero, circleLoop_one]
  have hnorm : ∀ t, ‖e t - c‖ = R := fun t => by rw [he, norm_circleLoop_sub, abs_of_pos hR]
  have hmem : ∀ t, e t ∈ closedBall c R := fun t => by
    rw [mem_closedBall, dist_eq_norm, hnorm]
  have hne : ∀ u ∈ S, ∀ t, e t ≠ u := fun u hu t h => by
    have := hnorm t; rw [h] at this; linarith [hS u hu]
  let G : C(𝕀, ℂ) := ⟨fun t => g (e t), hg.comp_continuous e.continuous hmem⟩
  let P : C(𝕀, ℂ) := ⟨fun t => ∏ u ∈ S, (e t - u) ^ n u, by fun_prop⟩
  have hG0 : ∀ t, G t ≠ 0 := fun t => hg0 _ (hmem t)
  have hP0 : ∀ t, P t ≠ 0 := fun t => Finset.prod_ne_zero_iff.mpr fun u hu =>
    pow_ne_zero _ (sub_ne_zero.mpr (hne u hu t))
  rw [windingNumber_mul (γ₁ := P) (γ₂ := G) (fun t => hγ t) hP0 hG0 (by simp [P, hloop])
    (by simp [G, hloop])]
  -- `g ∘ circle` is null-homotopic
  have hmem₂ : ∀ x : 𝕀 × 𝕀, c + (x.2 : ℂ) * (e x.1 - c) ∈ closedBall c R := fun x => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hnorm, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg x.2.2.1]
    nlinarith [x.2.2.2]
  let H : C(𝕀 × 𝕀, ℂ) := ⟨fun x => g (c + (x.2 : ℂ) * (e x.1 - c)),
    hg.comp_continuous (by fun_prop) hmem₂⟩
  have wG : windingNumber (ContinuousMap.const 𝕀 (g c)) 0 = windingNumber G 0 :=
    windingNumber_eq_of_homotopy H (fun x => hg0 _ (hmem₂ x)) (fun s => by simp [H, hloop])
      (fun t => by simp [H]) (fun t => by simp [H, G])
  rw [windingNumber_const] at wG
  rw [← wG, add_zero]
  -- the product
  let s : Multiset ℂ := S.val.bind fun u => Multiset.replicate (n u) u
  have hs : ∀ r ∈ s, ∀ t, e t ≠ r := fun r hr t => by
    obtain ⟨u, hu, hr⟩ := Multiset.mem_bind.mp hr
    rw [Multiset.eq_of_mem_replicate hr]; exact hne u hu t
  rw [windingNumber_mul_prod e hloop one_ne_zero s hs P (fun t => by
    simp only [P, ContinuousMap.coe_mk, one_mul, s, Multiset.map_bind, Multiset.prod_bind,
      Multiset.map_replicate, Multiset.prod_replicate, Finset.prod_eq_multiset_prod])]
  simp only [s, Multiset.map_bind, Multiset.sum_bind, Multiset.map_replicate,
    Multiset.sum_replicate, Finset.sum_eq_multiset_sum]
  congr 1
  refine Multiset.map_congr rfl (fun u hu => ?_)
  rw [he, windingNumber_circleLoop_of_lt c 1 (by rw [abs_of_pos hR]; exact hS u hu)]
  simp

/-- The closed disc is not discrete at its centre. -/
theorem accPt_closedBall_center (c : ℂ) {R : ℝ} (hR : 0 < R) : AccPt c (𝓟 (closedBall c R)) := by
  rw [accPt_iff_nhds]
  intro V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hδ : 0 < min ε R / 2 := by positivity
  refine ⟨c + ((min ε R / 2 : ℝ) : ℂ), ⟨hball ?_, ?_⟩, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hδ]
    linarith [min_le_left ε R]
  · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hδ]
    linarith [min_le_right ε R]
  · intro h
    have : ((min ε R / 2 : ℝ) : ℂ) = 0 := by linear_combination h
    exact hδ.ne' (by exact_mod_cast this)

/-- **Argument principle on a disc**: if `f` is analytic on a neighbourhood of the closed disc
`closedBall c R` and has no zero on the circle, the winding number of `f ∘ circle` around `0`
equals the number `∑ᶠ z, divisor f (closedBall c R) z` of zeros of `f` in the disc, counted with
multiplicity. -/
theorem argument_principle_disc {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hS : ∀ z ∈ sphere c R, f z ≠ 0)
    (γ : C(𝕀, ℂ)) (hγ : ∀ t, γ t = f (circleLoop c R 1 t)) :
    windingNumber γ 0 = ∑ᶠ z, MeromorphicOn.divisor f (closedBall c R) z := by
  set U := closedBall c R with hU
  set D := MeromorphicOn.divisor f U with hD
  have hUc : IsPreconnected U := (convex_closedBall c R).isPreconnected
  have hcR : c + (R : ℂ) ∈ sphere c R := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR]
  -- `f` does not vanish identically near any point of the disc
  have h₂f : ∀ u : U, meromorphicOrderAt f u ≠ ⊤ := by
    intro u h
    rw [(hf u u.2).meromorphicOrderAt_eq] at h
    have h' : analyticOrderAt f u = ⊤ := by
      cases h'' : analyticOrderAt f u
      · rfl
      · rw [h''] at h; simp at h
    have hz := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc u.2
      (analyticOrderAt_eq_top.mp h')
    exact hS _ hcR (hz (sphere_subset_closedBall hcR))
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c R)
  obtain ⟨g, hgA, hg0, hfg⟩ := hf.meromorphicOn.extract_zeros_poles h₂f hfin
  have hDnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf u
  set S := hfin.toFinset with hSdef
  have hmemS : ∀ u, u ∈ S ↔ D u ≠ 0 := fun u => by
    rw [hSdef, Set.Finite.mem_toFinset]; rfl
  set n : ℂ → ℕ := fun u => (D u).toNat with hn
  have hφ : ∀ z, (∏ᶠ u, (· - u) ^ D u) z = ∏ u ∈ S, (z - u) ^ n u := fun z => by
    rw [finprod_eq_prod_of_mulSupport_subset (s := S), Finset.prod_apply]
    · refine Finset.prod_congr rfl (fun u _ => ?_)
      simp only [Pi.pow_apply, n]
      rw [← zpow_natCast, Int.toNat_of_nonneg (hDnn u)]
    · intro u hu
      rw [Finset.mem_coe, hmemS]
      intro h0
      apply hu
      simp only [h0, zpow_zero]
  let F : ℂ → ℂ := fun z => (∏ u ∈ S, (z - u) ^ n u) * g z
  have hFA : AnalyticOnNhd ℂ F U := by
    refine AnalyticOnNhd.mul ?_ hgA
    exact Finset.analyticOnNhd_fun_prod S (fun u _ =>
      (analyticOnNhd_id.sub analyticOnNhd_const).pow _)
  have hfF : f =ᶠ[codiscreteWithin U] F := by
    refine hfg.trans (Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul, Pi.mul_apply, F]
    rw [← hD, hφ]
  have hEq : EqOn f F U := by
    rcases hf.eqOn_or_eventually_ne_of_preconnected hFA hUc with h | h
    · exact h
    exfalso
    have hbot : ∀ᶠ _ in codiscreteWithin U, False := (hfF.and h).mono fun x hx => hx.2 hx.1
    rw [eventually_false_iff_eq_bot] at hbot
    have hempty : (∅ : Set ℂ) ∈ codiscreteWithin U := by rw [hbot]; exact mem_bot
    rw [mem_codiscreteWithin_accPt] at hempty
    exact hempty c (mem_closedBall_self hR.le) (by
      rw [sdiff_empty]; exact accPt_closedBall_center c hR)
  -- the zeros lie in the open disc
  have hSin : ∀ u ∈ S, ‖u - c‖ < R := by
    intro u hu
    have hDu := (hmemS u).mp hu
    have huU : u ∈ U := D.supportWithinDomain hDu
    have hnu : n u ≠ 0 := by
      simp only [n]; have := hDnn u; omega
    have hfu : f u = 0 := by
      rw [hEq huU]
      simp only [F]
      rw [Finset.prod_eq_zero hu (by simp [hnu]), zero_mul]
    have hle : ‖u - c‖ ≤ R := by rwa [hU, mem_closedBall, dist_eq_norm] at huU
    refine lt_of_le_of_ne hle (fun h => hS u ?_ hfu)
    rw [mem_sphere, dist_eq_norm, h]
  have hmem : ∀ t, circleLoop c R 1 t ∈ U := fun t => by
    rw [hU, mem_closedBall, dist_eq_norm, norm_circleLoop_sub, abs_of_pos hR]
  rw [windingNumber_of_factor hR S n hSin hgA.continuousOn (fun z hz => hg0 ⟨z, hz⟩) γ
    (fun t => by rw [hγ t, hEq (hmem t)])]
  rw [finsum_eq_sum_of_support_subset (s := S) _ (fun u hu => by
    rw [Finset.mem_coe, hmemS]; exact hu)]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  simp only [n]
  exact Int.toNat_of_nonneg (hDnn u)

/-- **Rouché's theorem on a disc**: if `f` and `g` are analytic on a neighbourhood of
`closedBall c R` and `|f - g| < |g|` on the circle `|z - c| = R`, then `f` and `g` have the same
number of zeros in the disc, counted with multiplicity. -/
theorem rouche_disc {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (h : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖g z‖) :
    ∑ᶠ z, MeromorphicOn.divisor f (closedBall c R) z =
      ∑ᶠ z, MeromorphicOn.divisor g (closedBall c R) z := by
  have hg0 : ∀ z ∈ sphere c R, g z ≠ 0 := fun z hz h0 => by
    have := h z hz; rw [h0, norm_zero] at this; exact (norm_nonneg _).not_gt this
  have hf0 : ∀ z ∈ sphere c R, f z ≠ 0 := fun z hz h0 => by
    have := h z hz; rw [h0, zero_sub, norm_neg] at this; exact lt_irrefl _ this
  have hmem : ∀ t, circleLoop c R 1 t ∈ closedBall c R := fun t => by
    rw [mem_closedBall, dist_eq_norm, norm_circleLoop_sub, abs_of_pos hR]
  have hsph : ∀ t, circleLoop c R 1 t ∈ sphere c R := fun t => by
    rw [mem_sphere, dist_eq_norm, norm_circleLoop_sub, abs_of_pos hR]
  let γf : C(𝕀, ℂ) := ⟨fun t => f (circleLoop c R 1 t),
    hf.continuousOn.comp_continuous (circleLoop c R 1).continuous hmem⟩
  let γg : C(𝕀, ℂ) := ⟨fun t => g (circleLoop c R 1 t),
    hg.continuousOn.comp_continuous (circleLoop c R 1).continuous hmem⟩
  rw [← argument_principle_disc hR hf hf0 γf (fun t => rfl),
    ← argument_principle_disc hR hg hg0 γg (fun t => rfl)]
  exact windingNumber_eq_of_leash γf γg 0 (by simp [γf, circleLoop_zero, circleLoop_one])
    (by simp [γg, circleLoop_zero, circleLoop_one]) (fun t => by simpa [γf, γg] using h _ (hsph t))

end MLC.Foundations.Wind
