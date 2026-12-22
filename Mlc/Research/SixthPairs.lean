import Mlc.Research.SeventhsInWake
import Mlc.Research.WakeInduction
import Mlc.Research.TipWakes
import Mlc.Foundations.FDynPointSide

/-!
# The pairs of dynamical rays around `1/6` in the wake of the rays `1/7`, `2/7`

Put `L_n = 1/6 - 1/(42 · 4^n)`, `R_n = 1/6 + 5/(42 · 4^n)` (`sixthL`, `sixthR`): `(L_0, R_0) = (1/7, 2/7)`, the
intervals decrease to `1/6`, and `4 L_{n+1} = L_n + 1/2`, `4 R_{n+1} = R_n + 1/2`. Let `c ∈ M` be such that the rays `1/7`,
`2/7`, `4/7` land at a repelling fixed point `α` (`SeventhsAt`) and `c` is on the side `(1/7, 2/7)`.

* `sixth_pairs_land`: **the rays `L_n`, `R_n` of `f_c` land together, for every `n`.** The pair `L_{n+1}`, `R_{n+1}` is
  the pull-back of `L_n + 1/2`, `R_n + 1/2` in two steps (`exists_land_together_of_double`); in both steps the critical
  value is on the required side, because the sector `(8/7, 9/7)` is inside it (`SideIn.mono`).
* `sideData_sixth`: off the finite set `misiurewiczTail (2n + 1)`, `c` carries `SideData L_n R_n`.
* `sideIn_sevenths_of_mem_wake`: the hypotheses hold for every `c ∈ M` in the wake of the parameter rays `1/7`, `2/7`.

No induction on the wakes is needed, unlike at the tip `-2` (`TipWake.succ`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {r c α : ℂ}

/-! ## Transfer of the side of the critical value -/

/-- The side of the critical value in a larger sector. -/
theorem SideIn.mono (hc : c ∈ MandelbrotSet) {a b a' b' : ℝ} (hS : SideIn a b a b c) (haa : a' < a) (hbb : b < b')
    (hba' : b' < a' + 1) {w' : ℂ} (ha' : Tendsto (fun s : ℝ => dynRay c a' s) (𝓝[>] 1) (𝓝 w'))
    (hb' : Tendsto (fun s : ℝ => dynRay c b' s) (𝓝[>] 1) (𝓝 w')) : SideIn a' b' a' b' c := by
  obtain ⟨w, φ, s, hw₁, hw₂, hs, h1, h2, hJ⟩ := hS
  obtain ⟨φ', s', hs', h1', h2', hJ'⟩ := PtSide.mono (isInvBottcher_psiU hc) hc haa hbb hba'
    (tendsto_extRay_of_dynRay hw₁) (tendsto_extRay_of_dynRay hw₂) (tendsto_extRay_of_dynRay hb')
    (p := c) ⟨φ, s, hs, h1, h2, hJ⟩
  exact ⟨w', φ', s', ha', hb', hs', h1', h2', hJ'⟩

/-- The side of the critical value, after a shift of the angles by an integer. -/
theorem SideIn.add_int {a b : ℝ} (hS : SideIn a b a b c) (k : ℤ) :
    SideIn (a + k) (b + k) (a + k) (b + k) c := by
  obtain ⟨w, φ, s, hw₁, hw₂, hs, h1, h2, hJ⟩ := hS
  obtain ⟨φ', s', hs', h1', h2', hJ'⟩ := PtSide.add_int (p := c) ⟨φ, s, hs, h1, h2, hJ⟩ k
  exact ⟨w, φ', s', tendsto_dynRay_add_int k rfl hw₁, tendsto_dynRay_add_int k rfl hw₂, hs', h1', h2', hJ'⟩

/-! ## The angles -/

/-- The angle `L_n = 1/6 - 1/(42 · 4^n)`. -/
def sixthL (n : ℕ) : ℝ := 1 / 6 - 1 / (42 * 4 ^ n)

/-- The angle `R_n = 1/6 + 5/(42 · 4^n)`. -/
def sixthR (n : ℕ) : ℝ := 1 / 6 + 5 / (42 * 4 ^ n)

lemma sixthL_zero : sixthL 0 = 1 / 7 := by unfold sixthL; norm_num

lemma sixthR_zero : sixthR 0 = 2 / 7 := by unfold sixthR; norm_num

lemma four_mul_sixth_succ (n : ℕ) :
    4 * sixthL (n + 1) = sixthL n + 1 / 2 ∧ 4 * sixthR (n + 1) = sixthR n + 1 / 2 := by
  have h : (4 : ℝ) ^ n ≠ 0 := by positivity
  unfold sixthL sixthR
  rw [pow_succ]
  constructor <;> field_simp <;> ring

lemma sixth_bounds (n : ℕ) : 1 / 7 ≤ sixthL n ∧ sixthL n < 1 / 6 ∧ 1 / 6 < sixthR n ∧ sixthR n ≤ 2 / 7 := by
  induction n with
  | zero => rw [sixthL_zero, sixthR_zero]; norm_num
  | succ n ih =>
    obtain ⟨e1, e2⟩ := four_mul_sixth_succ n
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma sixth_succ_bounds (n : ℕ) : 9 / 56 ≤ sixthL (n + 1) ∧ sixthR (n + 1) ≤ 11 / 56 := by
  obtain ⟨e1, e2⟩ := four_mul_sixth_succ n
  obtain ⟨h1, -, -, h4⟩ := sixth_bounds n
  constructor <;> linarith

lemma sixthL_lt_succ (n : ℕ) : sixthL n < sixthL (n + 1) := by
  have := (four_mul_sixth_succ n).1
  linarith [(sixth_bounds n).2.1]

lemma sixthR_succ_lt (n : ℕ) : sixthR (n + 1) < sixthR n := by
  have := (four_mul_sixth_succ n).2
  linarith [(sixth_bounds n).2.2.1]

/-- The images of `L_n`, `R_n` under `2n + 1` doublings are `2/7`, `4/7` modulo `1`. -/
lemma pow_mul_sixth (n : ℕ) : ∃ N : ℤ, (2 : ℝ) ^ (2 * n + 1) * sixthL n = 2 / 7 + N ∧
    (2 : ℝ) ^ (2 * n + 1) * sixthR n = 4 / 7 + N := by
  induction n with
  | zero => exact ⟨0, by rw [sixthL_zero]; norm_num, by rw [sixthR_zero]; norm_num⟩
  | succ n ih =>
    obtain ⟨N, h1, h2⟩ := ih
    obtain ⟨e1, e2⟩ := four_mul_sixth_succ n
    have e : (2 : ℝ) ^ (2 * (n + 1) + 1) = 2 ^ (2 * n + 1) * 4 := by ring
    have e' : (2 : ℝ) ^ (2 * n + 1) * (1 / 2) = ((4 ^ n : ℤ) : ℝ) := by
      push_cast; rw [pow_succ, pow_mul]; norm_num [mul_assoc]
    refine ⟨N + 4 ^ n, ?_, ?_⟩
    · rw [e, mul_assoc, e1, mul_add, h1, e']; push_cast; ring
    · rw [e, mul_assoc, e2, mul_add, h2, e']; push_cast; ring

/-! ## The pairs of dynamical rays -/

/-- The rays `1/7`, `2/7`, `4/7` of `f_c` land at the repelling fixed point `α`. -/
structure SeventhsAt (c α : ℂ) : Prop where
  land₁ : Tendsto (fun s : ℝ => dynRay c (1 / 7) s) (𝓝[>] 1) (𝓝 α)
  land₂ : Tendsto (fun s : ℝ => dynRay c (2 / 7) s) (𝓝[>] 1) (𝓝 α)
  land₄ : Tendsto (fun s : ℝ => dynRay c (4 / 7) s) (𝓝[>] 1) (𝓝 α)
  fixed : fc c α = α
  repelling : 1 < ‖2 * α‖
  repelling₃ : 1 < ‖deriv ((fc c)^[3]) α‖

/-- **The rays `L_n`, `R_n` of `f_c` land together**, for every `n`, if the rays `1/7`, `2/7` land together and the critical
value is on their side `(1/7, 2/7)`. -/
theorem sixth_pairs_land (hc : c ∈ MandelbrotSet) (hS : SideIn (1 / 7) (2 / 7) (1 / 7) (2 / 7) c) (n : ℕ) :
    ∃ w : ℂ, Tendsto (fun s : ℝ => dynRay c (sixthL n) s) (𝓝[>] 1) (𝓝 w) ∧
      Tendsto (fun s : ℝ => dynRay c (sixthR n) s) (𝓝[>] 1) (𝓝 w) := by
  induction n with
  | zero =>
    rw [sixthL_zero, sixthR_zero]
    obtain ⟨w, φ, s, hw₁, hw₂, hrest⟩ := hS
    exact ⟨w, hw₁, hw₂⟩
  | succ n ih =>
    obtain ⟨w, hw₁, hw₂⟩ := ih
    have hψ := isInvBottcher_psiU hc
    obtain ⟨e1, e2⟩ := four_mul_sixth_succ n
    obtain ⟨h1, h2, h3, h4⟩ := sixth_bounds n
    obtain ⟨b1, b2⟩ := sixth_succ_bounds n
    obtain ⟨-, b3, b4, -⟩ := sixth_bounds (n + 1)
    obtain ⟨N, p1, p2⟩ := pow_mul_sixth (n + 1)
    have hS1 := hS.add_int 1
    -- the rays `L_n + 1/2`, `R_n + 1/2` land at `-w`
    have half : ∀ {φ : ℝ}, Tendsto (fun s : ℝ => dynRay c φ s) (𝓝[>] 1) (𝓝 w) →
        Tendsto (fun s : ℝ => dynRay c (φ + 1 / 2) s) (𝓝[>] 1) (𝓝 (-w)) := fun h =>
      tendsto_dynRay_of_extRay (hψ.tendsto_extRay_add_half hc (tendsto_extRay_of_dynRay h))
    -- the first pull-back: the rays `2 L_{n+1}`, `2 R_{n+1}`
    obtain ⟨u, hu₁, hu₂⟩ := exists_land_together_of_double hc (a := 2 * sixthL (n + 1))
      (b := 2 * sixthR (n + 1)) (by linarith) (k := 2 * (n + 1)) (p := 3) (by norm_num) (m₁ := 2 + 7 * N)
      (m₂ := 4 + 7 * N)
      (by
        have : (2 : ℝ) ^ (2 * (n + 1)) * (2 * sixthL (n + 1)) = 2 / 7 + N := by rw [← p1]; ring
        rw [this]; push_cast; ring)
      (by
        have : (2 : ℝ) ^ (2 * (n + 1)) * (2 * sixthR (n + 1)) = 4 / 7 + N := by rw [← p2]; ring
        rw [this]; push_cast; ring)
      (hS1.mono hc (by push_cast; linarith) (by push_cast; linarith) (by linarith)
        (w' := -w) (tendsto_dynRay_add_int 0 (by push_cast; linarith) (half hw₂))
        (tendsto_dynRay_add_int 1 (by push_cast; linarith) (half hw₁)))
    -- the second pull-back
    exact exists_land_together_of_double hc (a := sixthL (n + 1))
      (b := sixthR (n + 1)) (by linarith) (k := 2 * (n + 1) + 1) (p := 3) (by norm_num) (m₁ := 2 + 7 * N)
      (m₂ := 4 + 7 * N) (by rw [p1]; push_cast; ring) (by rw [p2]; push_cast; ring)
      (hS1.mono hc (by push_cast; linarith) (by push_cast; linarith) (by linarith)
        (w' := u) hu₂ (tendsto_dynRay_add_int 1 (by push_cast; ring) hu₁))

/-- The images of the rays `L_n`, `R_n` under `2n + 1` doublings land at `α`. -/
lemma SeventhsAt.tendsto_image (h : SeventhsAt c α) (n : ℕ) :
    Tendsto (fun s : ℝ => dynRay c (2 ^ (2 * n + 1) * sixthL n) s) (𝓝[>] 1) (𝓝 α) ∧
      Tendsto (fun s : ℝ => dynRay c (2 ^ (2 * n + 1) * sixthR n) s) (𝓝[>] 1) (𝓝 α) := by
  obtain ⟨N, h1, h2⟩ := pow_mul_sixth n
  exact ⟨tendsto_dynRay_add_int N h1 h.land₂, tendsto_dynRay_add_int N h2 h.land₄⟩

/-- **`SideData` of the pair `L_n`, `R_n`** at a parameter of `M` off the finite set `misiurewiczTail (2n + 1)`. -/
theorem sideData_sixth (hc : c ∈ MandelbrotSet) (h : SeventhsAt c α)
    (hS : SideIn (1 / 7) (2 / 7) (1 / 7) (2 / 7) c) {n : ℕ} (hcZ : c ∉ misiurewiczTail (2 * n + 1)) :
    SideData (sixthL n) (sixthR n) c := by
  obtain ⟨w, hw₁, hw₂⟩ := sixth_pairs_land hc hS n
  obtain ⟨hz₁, hz₂⟩ := h.tendsto_image n
  obtain ⟨N, p1, p2⟩ := pow_mul_sixth n
  obtain ⟨hne, hd⟩ := ne_and_deriv_ne_of_fixed_image h.fixed (iterate_landing hc _ hw₁ hz₁) hcZ
  exact ⟨α, w, 2 * n + 1, 3, 2 + 7 * N, 4 + 7 * N, by norm_num, by rw [p1]; push_cast; ring,
    by rw [p2]; push_cast; ring, hz₁, hz₂, h.repelling₃, hw₁, hw₂, hd, hne⟩

/-! ## The wake of the rays `1/7`, `2/7` -/

/-- **In the wake of the parameter rays `1/7`, `2/7`** the rays `1/7`, `2/7`, `4/7` of `f_c` land at a repelling fixed point,
and the critical value is on the side `(1/7, 2/7)`. -/
theorem sideIn_sevenths_of_mem_wake (hr : 16 * r ^ 2 + 4 * r + 7 = 0)
    (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r)) (h₂ : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r))
    (hc : c ∈ MandelbrotSet) (hcW : c ∈ wake (1 / 7) (2 / 7) r) :
    (∃ α, SeventhsAt c α) ∧ SideIn (1 / 7) (2 / 7) (1 / 7) (2 / 7) c := by
  have H : ∀ c ∈ MandelbrotSet, c ∈ wake (1 / 7) (2 / 7) r → ∃ α, SeventhsAt c α := fun c hc hcW => by
    obtain ⟨α, a1, a2, a4, hf, hrep, h3⟩ := sevenths_land_at_fixed_point hr h₁ h₂ hc hcW
    exact ⟨α, a1, a2, a4, hf, hrep, h3⟩
  refine ⟨H c hc hcW, ?_⟩
  refine sideIn_of_wake h₁ h₂ (by norm_num) le_rfl le_rfl (by norm_num) finite_empty ?_ c hc hcW (notMem_empty c)
  intro a ha haW _
  obtain ⟨α, h⟩ := H a ha haW
  refine ⟨α, α, 0, 3, 1, 2, by norm_num, by norm_num, by norm_num, by simpa using h.land₁,
    by simpa using h.land₂, h.repelling₃, h.land₁, h.land₂, by simp, ?_⟩
  rintro rfl
  have hf := h.fixed
  rw [fc_eq] at hf
  have h0 : a = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by linear_combination hf)
  have := h.repelling
  rw [h0] at this
  norm_num at this

/-- **E3.** For every `c ∈ M` in the wake of the parameter rays `1/7`, `2/7` and every `n`, the rays `L_n`, `R_n` of `f_c`
land together. -/
theorem sixth_pairs_land_of_mem_wake (hr : 16 * r ^ 2 + 4 * r + 7 = 0)
    (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r)) (h₂ : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r))
    (hc : c ∈ MandelbrotSet) (hcW : c ∈ wake (1 / 7) (2 / 7) r) (n : ℕ) :
    ∃ w : ℂ, Tendsto (fun s : ℝ => dynRay c (sixthL n) s) (𝓝[>] 1) (𝓝 w) ∧
      Tendsto (fun s : ℝ => dynRay c (sixthR n) s) (𝓝[>] 1) (𝓝 w) :=
  sixth_pairs_land hc (sideIn_sevenths_of_mem_wake hr h₁ h₂ hc hcW).2 n

end

end MLC.Quadratic
