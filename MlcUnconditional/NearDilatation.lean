import MlcUnconditional.NearMargins

/-! Section 13. Group all returns before estimating the dilatation. -/

open Set Filter Topology Complex NoWanderingDomains

namespace MLC.Qc
open MLC.Quadratic MLC.Research

variable {y₀ y η η₁ : ℂ} {p : ℕ} {F : LevelFrame y₀ p} {G : LevelFrame y p}
  {χ χi χ₁ χ₁i Θ Φ : ℂ → ℂ} {t a b s e c : ℝ} {V₁ : Set ℂ}

lemma LevelFrame.deriv_return_ne (F : LevelFrame y p) {z : ℂ} (hz : z ∈ F.E) (hn : z ≠ 0) :
    deriv (fc y)^[p] z ≠ 0 := by
  have hp := F.two_le
  have h : HasDerivAt (fc y) (2 * z) z := by
    rw [show fc y = fun w => w ^ 2 + y from funext (fc_eq y)]
    simpa using (hasDerivAt_pow 2 z).add_const y
  rw [show (fc y)^[p] = (fc y)^[p-1] ∘ fc y from funext fun w => (F.return_eq w).symm,
    deriv_comp z (differentiable_iter y _ _) h.differentiableAt, h.deriv]
  exact mul_ne_zero (F.deriv_iter_ne (by omega) hz) (mul_ne_zero two_ne_zero hn)

namespace NearDisc
variable (H : NearDisc F G η η₁ χ χi χ₁ χ₁i Θ Φ V₁ t a b s e c)
include H

local notation "ψ" => nearψ η η₁ χ χ₁i Θ Φ c

/-- On a neighbourhood of each point, two unramified iterates take the marking
to the base map. The number of returns need not be bounded. -/
lemma returns (n : ℕ) {z : ℂ} (hz : z ∈ lowD F η χ a) (hK : χ z ∉ K η)
    (hn : b / 2 < 2 ^ n * green_function η (χ z)) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A z ∧ deriv A z ≠ 0 ∧
      AnalyticAt ℂ B (ψ z) ∧ deriv B (ψ z) ≠ 0 ∧ ∀ᶠ w in 𝓝 z, B (ψ w) = Θ (A w) := by
  induction n generalizing z
  all_goals
    by_cases h : b / 2 < green_function η (χ z)
    · refine ⟨id, id, analyticAt_id, by simp, analyticAt_id, by simp, ?_⟩
      have hc := (H.X.compact_level (show b / 2 < t by linarith [H.hba,H.hat,H.hb])).isClosed
      have ho := hc.isOpen_compl.mem_nhds (show z ∉ {w ∈ F.D 0 | green_function η (χ w) ≤ b / 2} from fun q => h.not_ge q.2)
      filter_upwards [(lowD_open H.X a).mem_nhds hz,ho] with w hw hw'
      exact H.eq_Θ hw.1 (le_of_not_ge fun q => hw' ⟨hw.1,q⟩) hw.2
  · exact False.elim (h (by simpa using hn))
  · rename_i n ih
    have hl : 2 * green_function η (χ z) < a := by linarith [H.hba]
    have hzE := H.mem_E hz.1 hl
    obtain ⟨hyE,he⟩ := H.conj hzE hl hK
    have hK' : χ ((fc y₀)^[p] z) ∉ K η := by rw [H.X.conj z hzE]; exact mt fc_mem_K_iff.1 hK
    obtain ⟨A,B,hA,dA,hB,dB,eq⟩ := ih ⟨F.return_E hzE, by rw [H.ret hzE]; exact hl⟩ hK'
      (by rw [H.ret hzE, ← mul_assoc, ← pow_succ]; exact hn)
    rw [← he] at hB dB
    have f := (differentiable_iter y₀ p).analyticAt z
    have g := (differentiable_iter y p).analyticAt (ψ z)
    refine ⟨A ∘ (fc y₀)^[p], B ∘ (fc y)^[p], hA.comp f, ?_, hB.comp g, ?_, ?_⟩
    · rw [deriv_comp z hA.differentiableAt f.differentiableAt]
      exact mul_ne_zero dA (F.deriv_return_ne hzE (fun e => hK (by rw [e,H.X.zero]; exact zero_mem_K H.X.mem)))
    · rw [deriv_comp _ hB.differentiableAt g.differentiableAt]
      exact mul_ne_zero dB (G.deriv_return_ne hyE (fun e => (H.maps hz hK).2 (by rw [e,H.X₁.zero]; exact zero_mem_K H.X₁.mem)))
    · have hp := (H.coord hz.1 hK)
      obtain ⟨v,hv,_,ev,_⟩ := hp
      have U := ((continuous_green_function η).comp_continuousOn H.X.cont).continuousAt
        ((F.isOpen 0 F.pos).mem_nhds hz.1)
      have hh : ∀ᶠ w in 𝓝 z, 0 < green_function η (χ w) ∧ green_function η (χ w) < a / 2 :=
        U.eventually (Ioo_mem_nhds (by change 0 < green_function η (χ z); linarith)
          (by change green_function η (χ z) < _; linarith))
      filter_upwards [F.isOpen_E.mem_nhds hzE, hh, f.continuousAt.eventually eq] with w hw h1 h2
      have hk : χ w ∉ K η := fun q => h1.1.ne' ((green_function_eq_zero_iff_mem_K η _).2 q)
      simp only [Function.comp_apply, (H.conj hw (by linarith [h1.2]) hk).2]
      exact h2

lemma base_qc (z : ℂ) : QcAt (1 / 3) Θ z := by
  obtain ⟨β, hβ, hb⟩ := normInf_of_diffeo H.N.diffeo (by norm_num)
  exact qcAt_of_qc (by norm_num) hβ hb z

lemma disc_qc {z : ℂ} (hz : z ∈ lowD F η χ a) (hK : χ z ∉ K η) :
    QcAt (transBound (1 / 3)) ψ z := by
  obtain ⟨v,hv,_,ev,_⟩ := H.coord hz.1 hK
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b / 2 / v.im) one_lt_two
  obtain ⟨A,B,hA,dA,hB,dB,eq⟩ := H.returns n hz hK (by rw [ev]; exact (div_lt_iff₀ hv).mp hn)
  let L := hB.hasStrictDerivAt.localInverse _ _ _ dB
  have inv : ∀ᶠ u in 𝓝 (ψ z), L (B u) = u :=
    (hB.hasStrictDerivAt.hasStrictFDerivAt_equiv dB).eventually_left_inverse
  have qL : QcAt 0 L ((Θ ∘ A) z) := by
    rw [Function.comp_apply, ← eq.self_of_nhds]
    exact qcAt_of_holo (hB.analyticAt_localInverse dB)
      (by rw [(hB.hasStrictDerivAt.to_localInverse dB).hasDerivAt.deriv]; exact inv_ne_zero dB)
  have q := QcAt.comp le_rfl one_pos (by norm_num) (by norm_num) (H.base_qc (A z)) (qcAt_of_holo hA dA)
  refine (QcAt.comp (Real.sqrt_nonneg _) (compBound_lt le_rfl one_pos (by norm_num) (by norm_num))
    le_rfl one_pos qL q).congr ?_
  filter_upwards [eq, (H.ψ_cont hz hK).eventually inv] with w hw hw'
  simp only [Function.comp_apply, ← hw, hw']

/-- A common bound off the small filled Julia sets, independent of all frame data. -/
theorem marking_qc {z : ℂ} (hz : z ∉ (lowFrame H.X H.ha).all H.J₀) :
    QcAt (max (1 / 3) (transBound (transBound (1 / 3)))) H.R z := by
  by_cases h : z ∈ lowAll F η χ b
  · obtain ⟨j,hj,h1⟩ := H.lowAll_D H.hba h
    obtain ⟨h0,hlt⟩ := transBound_mem (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    have h2 : z ∈ F.D j ∧ (fc y₀)^[j] z ∈ lowD F η χ a := h1
    have q := H.disc_qc h2.2 (fun h' => hz ((H.J₀_iff hj h1).2 h'))
    exact (qcAt_subst (F' := G) (T := Θ) h0 hlt hj h1 q (H.R_disc hj h1 hz).2.1).mono (le_max_right _ _)
  · refine ((H.base_qc z).mono (le_max_left _ _)).congr ?_
    filter_upwards [(H.isClosed_lowAll (H.hba.trans H.hat)).isOpen_compl.mem_nhds h] with w hw using H.R_eq hw

end NearDisc
end MLC.Qc
