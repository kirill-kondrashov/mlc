import Mlc.Research.BlockItinerary
import Mlc.Research.YoccozReal

/-!
# Real parameters with an infinite critical orbit that satisfy the hypotheses of the theorem of Yoccoz

For a sequence `s` of `0` and `1` there is a real parameter `x ∈ [-2, -1.92]` whose critical orbit has the letters `A B B`, then the blocks `C A`
(`s n = 0`) and `C A B` (`s n = 1`); see `YoccozReal.lean` for the letters. It is found by nested intervals and the intermediate value theorem, see
`BlockItinerary.lean`; the theory of Milnor and Thurston is not used.

* `blockFamily`, `exists_stage_start`: the critical orbit over `[-2, -1.92]` satisfies the hypotheses of `BlockItinerary.lean`.
* `yoccozParam_of_itin`: the hypotheses of the theorem of Yoccoz, if `s n = 1` infinitely often.
* **`not_countable_yoccozParam`**, **`not_countable_real_parameterRealization`**: uncountably many real parameters with an infinite critical orbit
  satisfy the hypotheses, and Lemma T holds at them.

Steps X4 and X5 of `docs/plans/yoccoz_example.md`.
-/

open Filter Topology Set

namespace MLC.Quadratic

noncomputable section

/-! ## The critical orbit as a function of the parameter -/

/-- The interval of the parameters. -/
abbrev Jx : Set ℝ := Icc (-2) (-(48 / 25))

lemma Jx_sub {x : ℝ} (hx : x ∈ Jx) : x ∈ Ico (-2 : ℝ) (-3 / 4) := ⟨hx.1, by linarith [hx.2]⟩

lemma bR_pos' {x : ℝ} (hx : x ∈ Jx) : 0 < bR x := by linarith [bR_gt_half (Jx_sub hx).2]

lemma bR_eq {x : ℝ} (hx : x ∈ Jx) : bR x ^ 2 + x = -bR x := bR_sq (by linarith [hx.2])

lemma z_two {x : ℝ} (hx : x ∈ Jx) : bR x < x ^ 2 + x := by nlinarith [bR_le_one hx.1, hx.1, hx.2]

lemma z_three {x : ℝ} (hx : x ∈ Jx) : bR x < (x ^ 2 + x) ^ 2 + x := by
  have h1 : 1.76 ≤ x ^ 2 + x := by nlinarith [hx.1, hx.2]
  nlinarith [bR_le_one hx.1, hx.1]

/-- **The critical orbit over `[-2, -1.92]`.** -/
theorem blockFamily : BlockFamily Jx rorb bR where
  cont := continuous_rorb
  contb := continuous_bR.continuousOn
  pos := bR_pos'
  zero _ := rfl
  next _ _ _ e := by simp only [rorb, e]
  fix hx _ e := by
    have := bR_eq hx
    rcases e with e | e <;> simp only [rorb, e, neg_sq, this]
  left {x} hx n h0 h1 := by
    show rorb x n ^ 2 + x < _
    have := bR_eq hx
    nlinarith
  two {x} hx := by simpa [rorb] using (z_two hx).le
  three {x} hx := by simpa [rorb] using (z_three hx).le

/-- The start: the letters `A B B`, then `C`. -/
lemma exists_stage_start : ∃ q, BlockFamily.Stage Jx rorb bR 4 q := by
  have hJ : uIcc (-2 : ℝ) (-(48 / 25)) ⊆ Jx := by rw [uIcc_of_le (by norm_num)]
  obtain ⟨q, hq, -⟩ := blockFamily.exists_stage (k := 4) hJ (by have := bR_le_one (x := -2) le_rfl; norm_num [rorb]; linarith) (by norm_num [rorb])
  exact ⟨q, hq⟩

/-- **The hypotheses of the theorem of Yoccoz hold**, if the block `C A B` occurs infinitely often. -/
theorem yoccozParam_of_itin {s : ℕ → Bool} {x : ℝ} (h : BlockFamily.Itin Jx rorb bR s x) (hs : ∀ X, ∃ n, X ≤ n ∧ s n = true) : YoccozParam (x : ℂ) := by
  refine yoccozParam_of_letters (Jx_sub h.mem) (h.ne_neg blockFamily) (fun X => ?_) fun j hj => h.separated blockFamily hj
  obtain ⟨n, hn, hn'⟩ := hs X
  exact ⟨blockTime s n + 2, by have := le_blockTime s n; omega, h.lt_B blockFamily hn'⟩

/-! ## Uncountably many parameters -/

/-- **Uncountably many real parameters with an infinite critical orbit satisfy the hypotheses of the theorem of Yoccoz.** -/
theorem not_countable_yoccozParam :
    ¬ {x : ℝ | YoccozParam (x : ℂ) ∧ (range fun n => (fc (x : ℂ))^[n] 0).Infinite}.Countable := by
  refine blockFamily.not_countable exists_stage_start fun s x hs hrun h => ⟨yoccozParam_of_itin h hs, infinite_range_of_injective fun m n e => ?_⟩
  have e' : (fc (x : ℂ))^[m] 0 = (fc (x : ℂ))^[n] 0 := e
  rw [iterate_eq_rorb, iterate_eq_rorb] at e'
  exact h.injective blockFamily hs hrun (Complex.ofReal_injective e')

/-- **Lemma T holds at uncountably many real parameters with an infinite critical orbit.** -/
theorem not_countable_real_parameterRealization :
    ¬ {x : ℝ | (x : ℂ) ∈ MandelbrotSet ∧ (range fun n => (fc (x : ℂ))^[n] 0).Infinite ∧
      ∀ bud : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud)}.Countable := by
  intro hc
  refine not_countable_yoccozParam (hc.mono ?_)
  rintro x ⟨h1, h2⟩
  exact ⟨h1.choose, h2, h1.nonempty_parameterRealization⟩

end

end MLC.Quadratic
