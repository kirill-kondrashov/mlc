import Mlc.Research.Wave.WT1Steps
/-!
# The arithmetic-geometric mean iteration (node T.2.1.2.3.2.2.1.1.2.1.1)

The iteration `(a, b) ↦ ((a + b)/2, √(a b))` started at `0 < b ≤ a` keeps the ordering
`b ≤ b_n ≤ a_n ≤ a`, the first coordinate decreases, the second increases, the difference is at most
`(a - b)/2ⁿ`, one step contracts it quadratically (`agm_step`), and both sequences converge to a
common limit, the AGM of `a` and `b`. This is the elementary core of Gauss's formula for the complete
elliptic integrals used in the asymptotics of the Grötzsch modulus; the formula itself and the
asymptotics `AGM(1, k) ~ π / (2 log (4/k))` are in `WT1AgmGauss.lean`.
-/

namespace MLC.Research.WT1

open Filter Topology Set

/-- One step of the AGM iteration. -/
noncomputable def agmStep (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 + p.2) / 2, Real.sqrt (p.1 * p.2))

/-- The AGM iteration started at `(a, b)`. -/
noncomputable def agmSeq (a b : ℝ) (n : ℕ) : ℝ × ℝ := agmStep^[n] (a, b)

theorem agmSeq_succ (a b : ℝ) (n : ℕ) : agmSeq a b (n + 1) = agmStep (agmSeq a b n) := by
  simp only [agmSeq, Function.iterate_succ_apply']

theorem agmSeq_succ_fst (a b : ℝ) (n : ℕ) :
    (agmSeq a b (n + 1)).1 = ((agmSeq a b n).1 + (agmSeq a b n).2) / 2 := by
  rw [agmSeq_succ]
  rfl

theorem agmSeq_succ_snd (a b : ℝ) (n : ℕ) :
    (agmSeq a b (n + 1)).2 = Real.sqrt ((agmSeq a b n).1 * (agmSeq a b n).2) := by
  rw [agmSeq_succ]
  rfl

/-- The invariant of the iteration: `b ≤ b_n ≤ a_n ≤ a`. -/
theorem agmSeq_inv {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (n : ℕ) :
    b ≤ (agmSeq a b n).2 ∧ (agmSeq a b n).2 ≤ (agmSeq a b n).1 ∧ (agmSeq a b n).1 ≤ a := by
  induction n with
  | zero => simp [agmSeq, hba]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨s1, s2, s3, -⟩ := agm_step (hb.trans_le h1) h2
    rw [agmSeq_succ_fst, agmSeq_succ_snd]
    exact ⟨h1.trans s1, s2, s3.trans h3⟩

/-- **Quadratic convergence of one step.** -/
theorem agmSeq_quadratic {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) (n : ℕ) :
    (agmSeq a b (n + 1)).1 - (agmSeq a b (n + 1)).2 ≤
      ((agmSeq a b n).1 - (agmSeq a b n).2) ^ 2 / (8 * (agmSeq a b (n + 1)).2) := by
  obtain ⟨h1, h2, -⟩ := agmSeq_inv hb hba n
  rw [agmSeq_succ_fst, agmSeq_succ_snd]
  exact (agm_step (hb.trans_le h1) h2).2.2.2

/-- **The AGM iteration converges.** Both sequences converge to a common limit `L ∈ [b, a]`. -/
theorem agm_tendsto {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    ∃ L : ℝ, b ≤ L ∧ L ≤ a ∧ Tendsto (fun n => (agmSeq a b n).1) atTop (𝓝 L) ∧
      Tendsto (fun n => (agmSeq a b n).2) atTop (𝓝 L) := by
  have hinv := agmSeq_inv hb hba
  have hAanti : Antitone fun n => (agmSeq a b n).1 := antitone_nat_of_succ_le fun n => by
    obtain ⟨h1, h2, -⟩ := hinv n
    rw [agmSeq_succ_fst]
    exact (agm_step (hb.trans_le h1) h2).2.2.1
  have hBmono : Monotone fun n => (agmSeq a b n).2 := monotone_nat_of_le_succ fun n => by
    obtain ⟨h1, h2, -⟩ := hinv n
    rw [agmSeq_succ_snd]
    exact (agm_step (hb.trans_le h1) h2).1
  have hAbdd : BddBelow (range fun n => (agmSeq a b n).1) :=
    ⟨b, by rintro _ ⟨n, rfl⟩; exact (hinv n).1.trans (hinv n).2.1⟩
  have hBbdd : BddAbove (range fun n => (agmSeq a b n).2) :=
    ⟨a, by rintro _ ⟨n, rfl⟩; exact (hinv n).2.1.trans (hinv n).2.2⟩
  have hAt := tendsto_atTop_ciInf hAanti hAbdd
  have hBt := tendsto_atTop_ciSup hBmono hBbdd
  have hdef : ∀ n, (agmSeq a b n).1 - (agmSeq a b n).2 ≤ (a - b) / 2 ^ n := by
    intro n
    induction n with
    | zero => simp [agmSeq]
    | succ n ih =>
      obtain ⟨h1, h2, -⟩ := hinv n
      have hs := (agm_step (hb.trans_le h1) h2).1
      rw [agmSeq_succ_fst, agmSeq_succ_snd, pow_succ, ← div_div]
      have : (agmSeq a b n).2 ≤ Real.sqrt ((agmSeq a b n).1 * (agmSeq a b n).2) := hs
      linarith
  have hzero : Tendsto (fun n => (agmSeq a b n).1 - (agmSeq a b n).2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sub_nonneg.2 (hinv n).2.1) hdef
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
  have hLM : (⨅ n, (agmSeq a b n).1) = ⨆ n, (agmSeq a b n).2 :=
    sub_eq_zero.1 (tendsto_nhds_unique (hAt.sub hBt) hzero)
  refine ⟨⨅ n, (agmSeq a b n).1, ?_, ?_, hAt, hLM ▸ hBt⟩
  · exact le_ciInf fun n => (hinv n).1.trans (hinv n).2.1
  · exact (ciInf_le hAbdd 0).trans (hinv 0).2.2

end MLC.Research.WT1
