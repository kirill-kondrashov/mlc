import Mlc.Research.Wave.WALTypeSeq
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The relative periods `i + 2` lie outside the published growth classes

The repository (`Mlc/Research/Wave/WALTypeSeq.lean`, `unbounded_not_covered`) treats the case
`m_i = 1`, `p_i = ±1` of the Cheraghi–Shishikura class `QG_N` and paraphrases of Levin's
conditions. This file states the classes **in their published forms** and proves that the
satellite type sequences with relative periods `q_i = i + 2` (indexed from `i = 0`, so
`q = 2, 3, 4, …`) lie outside all of them, for every choice of the numerators.

* `MCF`, `MCF.den`, `MCF.InQG`: the modified continued fractions `⟨m_i : b_{i,j} : ε_{i,j}⟩` of
  Cheraghi–Shishikura (arXiv:1509.07843, §6.1–6.2: `b_{i,j} ≥ 2`, `ε_{i,j} = ±1`,
  `q_{i,l+1} = b_{i,l+1} q_{i,l} + ε_{i,l} q_{i,l-1}`, `q_{i,0} = 1`, `q_{i,-1} = 0`) and the
  class `QG_N` of the introduction: `b_{1,1} ≥ N`, `b_{i,j+1} ≥ b_{i,j}²`, `b_{i+1,1} ≥ q_i²`.
* `MCF.first_le_den` (their (39)): `q_i ≥ b_{i,1}`; hence `MCF.den_sq_le_of_inQG`: in `QG_N`,
  `q_{i+1} ≥ q_i²`, and `MCF.not_inQG_of_den`: no modified continued fraction with denominators
  `i + 2` lies in any `QG_N`.
* `levinRelative_not` (Levin's relative growth, quoted by Cheraghi–Shishikura after Theorem D):
  `limsup q_{n+1}/(q_1 ⋯ q_n)² > 0` fails for `q_i = i + 2`, with `limsup` in `EReal`.
* `levinExp_not` (Levin, arXiv:0710.4406, abstract, first theorem): `limsup k_m⁻¹ log |p_m| > 0`,
  `k_m = q_1 ⋯ q_m` the renormalization periods, fails for every numerators `1 ≤ |p_m| ≤ q_m`.
* `levinNonLC_not` (second theorem of the same abstract): `limsup |t_{m+1}|^{1/q_m} < 1` fails for
  every rotation numbers `t_m = p_m/q_m ∈ [-1/2, 1/2] ∖ {0}`; the limsup equals `1`.
-/

namespace MLC.Foundations.Form

open Filter Topology MLC.Research.WAL

noncomputable section

/-! ### Modified continued fractions and the class `QG_N` -/

/-- The recursion of the denominators of `[⟨b_j : ε_j⟩_{j=1}^l]`, shifted by one:
`mcfQ b ε (l + 1) = q_l`, with `mcfQ b ε 0 = q_{-1} = 0` and `mcfQ b ε 1 = q_0 = 1`. -/
def mcfQ (b : ℕ → ℕ) (ε : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (l + 2) => (b (l + 1) : ℤ) * mcfQ b ε (l + 1) + ε l * mcfQ b ε l

/-- A sequence `⟨m_i : b_{i,j} : ε_{i,j}⟩` of modified continued fractions (Cheraghi–Shishikura,
§6.2), indexed by `i = 0, 1, …` (their `i = 1, 2, …`) and `j = 1, …, m_i`. -/
structure MCF where
  m : ℕ → ℕ
  b : ℕ → ℕ → ℕ
  ε : ℕ → ℕ → ℤ
  one_le_m : ∀ i, 1 ≤ m i
  two_le_b : ∀ i j, 1 ≤ j → j ≤ m i → 2 ≤ b i j
  ε_sign : ∀ i j, ε i j = 1 ∨ ε i j = -1

namespace MCF

/-- The denominator `q_i = q_{i, m_i}` of the `i`-th rational number. -/
def den (D : MCF) (i : ℕ) : ℤ := mcfQ (D.b i) (D.ε i) (D.m i + 1)

/-- The class `QG_N` of Cheraghi–Shishikura (arXiv:1509.07843, introduction):
`b_{1,1} ≥ N`, `b_{i,j+1} ≥ b_{i,j}²` for `1 ≤ j ≤ m_i - 1`, and `b_{i+1,1} ≥ q_i²`. -/
def InQG (N : ℕ) (D : MCF) : Prop :=
  N ≤ D.b 0 1 ∧ (∀ i j, 1 ≤ j → j ≤ D.m i - 1 → D.b i j ^ 2 ≤ D.b i (j + 1)) ∧
    ∀ i, D.den i ^ 2 ≤ (D.b (i + 1) 1 : ℤ)

/-- Inequality (39) of Cheraghi–Shishikura: `0 ≤ q_{l-1} < q_l` for `l ≤ m`. -/
theorem mcfQ_strictMono (D : MCF) (i : ℕ) :
    ∀ l, l ≤ D.m i → 0 ≤ mcfQ (D.b i) (D.ε i) l ∧
      mcfQ (D.b i) (D.ε i) l < mcfQ (D.b i) (D.ε i) (l + 1) := by
  intro l
  induction l with
  | zero => intro _; simp [mcfQ]
  | succ l ih =>
    intro hl
    obtain ⟨h0, h1⟩ := ih (by omega)
    have hb : (2 : ℤ) ≤ D.b i (l + 1) := by exact_mod_cast D.two_le_b i (l + 1) (by omega) hl
    have hε : -1 ≤ D.ε i l := by rcases D.ε_sign i l with h | h <;> rw [h] <;> norm_num
    refine ⟨by linarith, ?_⟩
    show mcfQ (D.b i) (D.ε i) (l + 1) <
      (D.b i (l + 1) : ℤ) * mcfQ (D.b i) (D.ε i) (l + 1) + D.ε i l * mcfQ (D.b i) (D.ε i) l
    nlinarith

/-- `q_{i,1} = b_{i,1}`. -/
theorem mcfQ_two (b : ℕ → ℕ) (ε : ℕ → ℤ) : mcfQ b ε 2 = b 1 := by
  simp [mcfQ]

/-- The denominator is at least the first partial quotient: `q_i ≥ b_{i,1}`. -/
theorem first_le_den (D : MCF) (i : ℕ) : (D.b i 1 : ℤ) ≤ D.den i := by
  have hmono : ∀ l, 1 ≤ l → l ≤ D.m i →
      mcfQ (D.b i) (D.ε i) 2 ≤ mcfQ (D.b i) (D.ε i) (l + 1) := by
    intro l hl1 hl
    induction l with
    | zero => omega
    | succ l ih =>
      rcases Nat.eq_zero_or_pos l with h | h
      · subst h; exact le_rfl
      · exact (ih h (by omega)).trans (D.mcfQ_strictMono i (l + 1) hl).2.le
  rw [← mcfQ_two (D.b i) (D.ε i)]
  exact hmono (D.m i) (D.one_le_m i) le_rfl

/-- **In `QG_N` the denominators grow at least quadratically**: `q_{i+1} ≥ q_i²`. -/
theorem den_sq_le_of_inQG {N : ℕ} {D : MCF} (h : D.InQG N) (i : ℕ) :
    D.den i ^ 2 ≤ D.den (i + 1) :=
  (h.2.2 i).trans (D.first_le_den (i + 1))

/-- **No sequence of modified continued fractions with denominators `q_i = i + 2` lies in any
`QG_N`.** -/
theorem not_inQG_of_den (D : MCF) (hD : ∀ i, D.den i = i + 2) (N : ℕ) : ¬ D.InQG N := by
  intro h
  have := den_sq_le_of_inQG h 0
  rw [hD 0, hD 1] at this
  norm_num at this

/-- Non-vacuity of the class: the `m_i = 1` sequence with `b_{i,1} = 2^{2^i}` lies in `QG_2`. -/
def doublyExp : MCF where
  m := fun _ => 1
  b := fun i _ => 2 ^ 2 ^ i
  ε := fun _ _ => 1
  one_le_m := fun _ => le_rfl
  two_le_b := fun i _ _ _ => by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)
  ε_sign := fun _ _ => Or.inl rfl

theorem doublyExp_inQG : doublyExp.InQG 2 := by
  refine ⟨?_, ?_, ?_⟩
  · show 2 ≤ 2 ^ 2 ^ 0; norm_num
  · intro i j hj hj'; simp [doublyExp] at hj'; omega
  · intro i
    show (mcfQ (fun _ => 2 ^ 2 ^ i) (fun _ => 1) 2) ^ 2 ≤ ((2 ^ 2 ^ (i + 1) : ℕ) : ℤ)
    rw [mcfQ_two]
    push_cast
    rw [← pow_mul, pow_succ]

end MCF

/-! ### Levin's conditions -/

/-- The relative periods `q_i = i + 2`. -/
def gapPeriods : ℕ → ℕ := fun i => i + 2

lemma succ_le_factorial (n : ℕ) : n + 1 ≤ (n + 1).factorial := Nat.self_le_factorial _

/-- Levin's relative growth condition in its published form (as quoted by Cheraghi–Shishikura,
after Theorem D): `limsup_n q_{n+1} / (q_1 ⋯ q_n)² > 0`, with the limsup taken in `EReal` (with
`0`-based indices, `q_n / (q_0 ⋯ q_{n-1})²`). -/
def LevinRelativeLimsup (q : ℕ → ℕ) : Prop :=
  0 < limsup (fun n => (((q n : ℝ) / (totalPeriod q n : ℝ) ^ 2 : ℝ) : EReal)) atTop

/-- A nonnegative real sequence tending to `0` has `EReal`-limsup `0`. -/
lemma limsup_coe_eq_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    limsup (fun n => (u n : EReal)) atTop = 0 := by
  have : Tendsto (fun n => (u n : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) := EReal.tendsto_coe.2 hu
  simpa using this.limsup_eq

lemma tendsto_inv_succ : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  ring

/-- **The periods `i + 2` violate Levin's relative growth condition.** -/
theorem levinRelative_not : ¬ LevinRelativeLimsup gapPeriods := by
  unfold LevinRelativeLimsup
  rw [limsup_coe_eq_zero]
  · exact lt_irrefl 0
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) tendsto_inv_succ
  have ht : totalPeriod gapPeriods n = (n + 1).factorial := totalPeriod_succ_add_two n
  rw [ht]
  have h1 : ((n : ℝ) + 1) ≤ ((n + 1).factorial : ℝ) := by exact_mod_cast succ_le_factorial n
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [gapPeriods]
  push_cast
  rw [div_le_div_iff₀ (by positivity) hpos]
  nlinarith

/-- Levin's exponential condition (arXiv:0710.4406, abstract): `limsup k_m⁻¹ log |p_m| > 0`, where
`t_m = p_m / q_m` are the rotation numbers and `k_m = q_1 ⋯ q_m` the renormalization periods
(`0`-based: `k_m = q_0 ⋯ q_m`). -/
def LevinExpLimsup (q : ℕ → ℕ) (p : ℕ → ℤ) : Prop :=
  0 < limsup (fun m => ((Real.log |(p m : ℝ)| / (totalPeriod q (m + 1) : ℝ) : ℝ) : EReal)) atTop

/-- **The periods `i + 2` violate Levin's exponential condition for all numerators
`1 ≤ |p_m| ≤ q_m`.** -/
theorem levinExp_not (p : ℕ → ℤ) (hp1 : ∀ m, 1 ≤ |p m|) (hpq : ∀ m, |p m| ≤ gapPeriods m) :
    ¬ LevinExpLimsup gapPeriods p := by
  unfold LevinExpLimsup
  rw [limsup_coe_eq_zero]
  · exact lt_irrefl 0
  have hp1' : ∀ m, (1 : ℝ) ≤ |(p m : ℝ)| := fun m => by
    rw [← Int.cast_abs]; exact_mod_cast hp1 m
  refine squeeze_zero (fun m => ?_) (fun m => ?_) tendsto_inv_succ
  · have := Real.log_nonneg (hp1' m)
    positivity
  have ht : totalPeriod gapPeriods (m + 1) = (m + 2).factorial := totalPeriod_succ_add_two (m + 1)
  rw [ht]
  have hpq' : |(p m : ℝ)| ≤ (m : ℝ) + 2 := by
    rw [← Int.cast_abs]
    have := hpq m
    simp only [gapPeriods] at this
    exact_mod_cast this
  have hlog : Real.log |(p m : ℝ)| ≤ (m : ℝ) + 2 :=
    (Real.log_le_sub_one_of_pos (by linarith [hp1' m])).trans (by linarith)
  have hfac : ((m : ℝ) + 2) * ((m : ℝ) + 1) ≤ ((m + 2).factorial : ℝ) := by
    have : (m + 2) * (m + 1) ≤ (m + 2).factorial := by
      rw [Nat.factorial_succ]
      exact Nat.mul_le_mul_left _ (Nat.self_le_factorial _)
    exact_mod_cast this
  have hpos : (0 : ℝ) < ((m + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_div_iff₀ hpos (by positivity)]
  have := Real.log_nonneg (hp1' m)
  nlinarith

/-- Levin's condition for the non-local connectivity of the Julia set (arXiv:0710.4406,
abstract, second theorem): `limsup |t_{m+1}|^{1/q_m} < 1` (together with `q_m → ∞`). -/
def LevinNonLCLimsup (q : ℕ → ℕ) (t : ℕ → ℝ) : Prop :=
  limsup (fun m => ((|t (m + 1)| ^ ((1 : ℝ) / q m) : ℝ) : EReal)) atTop < 1

/-- **The periods `i + 2` violate Levin's second condition for all rotation numbers
`t_m = p_m / q_m` with `p_m ≠ 0` and `|t_m| ≤ 1/2`**: the limsup is `1`. -/
theorem levinNonLC_not (p : ℕ → ℤ) (hp0 : ∀ m, p m ≠ 0)
    (hhalf : ∀ m, |(p m : ℝ) / gapPeriods m| ≤ 1 / 2) :
    ¬ LevinNonLCLimsup gapPeriods (fun m => (p m : ℝ) / gapPeriods m) := by
  unfold LevinNonLCLimsup
  set y : ℕ → ℝ := fun m => |(p (m + 1) : ℝ) / gapPeriods (m + 1)| ^ ((1 : ℝ) / gapPeriods m)
  -- lower bound `(1/(m+3))^{1/(m+2)}`, which tends to `1`
  have hlow : ∀ m : ℕ, Real.exp (-(Real.log ((m : ℝ) + 3) / ((m : ℝ) + 2))) ≤ y m := by
    intro m
    have hq : (0 : ℝ) < (m : ℝ) + 3 := by positivity
    have habs : 1 / ((m : ℝ) + 3) ≤ |(p (m + 1) : ℝ) / gapPeriods (m + 1)| := by
      simp only [gapPeriods]
      push_cast
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1 + 2)]
      have h1 : (1 : ℝ) ≤ |(p (m + 1) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (hp0 (m + 1))
      rw [div_le_div_iff₀ hq (by positivity)]
      nlinarith
    calc Real.exp (-(Real.log ((m : ℝ) + 3) / ((m : ℝ) + 2)))
        = (1 / ((m : ℝ) + 3)) ^ ((1 : ℝ) / gapPeriods m) := by
          rw [Real.rpow_def_of_pos (by positivity), Real.log_div one_ne_zero hq.ne', Real.log_one]
          simp only [gapPeriods]
          push_cast
          ring_nf
      _ ≤ y m := by
          apply Real.rpow_le_rpow (by positivity) habs (by positivity)
  have hup : ∀ m : ℕ, y m ≤ 1 := by
    intro m
    apply Real.rpow_le_one (abs_nonneg _) ((hhalf (m + 1)).trans (by norm_num)) (by positivity)
  have hlim : Tendsto (fun m : ℕ => Real.exp (-(Real.log ((m : ℝ) + 3) / ((m : ℝ) + 2))))
      atTop (𝓝 1) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    have h2 : Tendsto (fun m : ℕ => (m : ℝ) + 3) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h3 := (h1.comp h2)
    have h4 : Tendsto (fun m : ℕ => Real.log ((m : ℝ) + 3) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      refine h3.congr fun m => ?_
      simp only [Function.comp, pow_one]
      congr 1
      ring
    have h4' : Tendsto (fun m : ℕ => -(Real.log ((m : ℝ) + 3) / ((m : ℝ) + 2))) atTop (𝓝 0) := by
      simpa using h4.neg
    have h5 := (Real.continuous_exp.tendsto 0).comp h4'
    simpa [Function.comp_def] using h5
  have hy : Tendsto y atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow hup
  have : limsup (fun m => (y m : EReal)) atTop = 1 := by
    have := (EReal.tendsto_coe.2 hy).limsup_eq
    simpa using this
  rw [show (fun m => ((|(fun m => (p m : ℝ) / gapPeriods m) (m + 1)| ^ ((1 : ℝ) / gapPeriods m) :
      ℝ) : EReal)) = fun m => (y m : EReal) from rfl, this]
  exact lt_irrefl 1

/-- **The gap**: the relative periods `q_i = i + 2` are unbounded and lie outside every
`QG_N` (for every modified continued fraction with these denominators), and violate Levin's
relative growth condition, Levin's exponential condition and Levin's second condition, for all
admissible numerators. -/
theorem gap_outside_published_classes :
    (∀ P : ℕ, ∃ i, P < gapPeriods i) ∧
    (∀ (D : MCF), (∀ i, D.den i = i + 2) → ∀ N, ¬ D.InQG N) ∧
    ¬ LevinRelativeLimsup gapPeriods ∧
    (∀ p : ℕ → ℤ, (∀ m, p m ≠ 0) → (∀ m, |(p m : ℝ) / gapPeriods m| ≤ 1 / 2) →
      ¬ LevinExpLimsup gapPeriods p ∧
      ¬ LevinNonLCLimsup gapPeriods (fun m => (p m : ℝ) / gapPeriods m)) := by
  refine ⟨fun P => ⟨P, by simp [gapPeriods]⟩, fun D hD N => MCF.not_inQG_of_den D hD N,
    levinRelative_not, fun p hp0 hhalf => ⟨?_, levinNonLC_not p hp0 hhalf⟩⟩
  refine levinExp_not p (fun m => Int.one_le_abs (hp0 m)) fun m => ?_
  have h := hhalf m
  have hq : (0 : ℝ) < gapPeriods m := by simp [gapPeriods]; positivity
  rw [abs_div, abs_of_pos hq, div_le_iff₀ hq] at h
  have h' : |(p m : ℝ)| ≤ gapPeriods m := by linarith
  rw [← Int.cast_abs] at h'
  exact_mod_cast h'

end

end MLC.Foundations.Form
