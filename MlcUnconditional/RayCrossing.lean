import MlcUnconditional.OwnConverse
import MlcUnconditional.RayDomain
import MlcUnconditional.ParaRel

/-!
# The deep parameter pieces of a copy do not cross rays of small period

Let `C` be a copy by rays of period `q` at `c ∈ M`, and let `P_n` be its parameter pieces.

* `RayCopy.not_mem_piece_add`: at a parameter of `P_n` the points `f^a(0)` and `f^{a+p}(0)`, `1 ≤ p < q`, are in different pieces of the puzzle of the copy, from a depth on that depends on `a` only.
* **`RayCopy.no_ray`**: so `P_n` contains no point of a parameter ray whose angle `ξ` has `2^{l+p} ξ = 2^l ξ` mod 1, if `n` is large with respect to `l + p`.
* `RayCopy.not_mem_graph`: at a parameter of `P_n ∩ M` the points `f^N(z)`, for `z` in the critical piece of the copy, are not on a graph of rays of period `p < q`.
* **`RayCopy.subset_famParaPiece`**: let a system of rays of period `p < q` be given over a domain `W'` as in `exists_convex_domain`. If a deep `P_n` meets `W'`, it is in one parameter piece of this system, of any given depth.

This is steps 1 and 2 of `docs/plans/gap_copies.md`. Nothing of the external project is imported.
-/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Quadratic

noncomputable section

open MLC.Necklace (rel_const critF_eq_iterate)

namespace RayCopy

variable {c : ℂ} {q : ℕ}

/-- The parameter piece of the depth `n`. -/
abbrev para (C : RayCopy c q) (n : ℕ) : Set ℂ := famParaPiece C.Γ C.ρ C.W n c

lemma self_mem_para (C : RayCopy c q) (n : ℕ) : c ∈ C.para n := mem_connectedComponentIn ⟨C.mem, C.dom n⟩

lemma isOpen_para (C : RayCopy c q) (n : ℕ) : IsOpen (C.para n) := C.fam.isOpen_famParaPiece n

lemma para_anti (C : RayCopy c q) {m n : ℕ} (h : m ≤ n) : C.para n ⊆ C.para m := C.fam.famParaPiece_anti C.pos h

lemma mem_W (C : RayCopy c q) {n : ℕ} {x : ℂ} (hx : x ∈ C.para n) : x ∈ C.W := (connectedComponentIn_subset _ _ hx).1

lemma para_eq (C : RayCopy c q) {n : ℕ} {x : ℂ} (hx : x ∈ C.para n) : famParaPiece C.Γ C.ρ C.W n x = C.para n := (connectedComponentIn_eq hx).symm

/-- The puzzle of the copy at another parameter. -/
def baseAt (C : RayCopy c q) {x : ℂ} (hx : x ∈ C.W) : PuzzleBase x := C.fam.toGraphFamily.base hx C.pos

lemma orbit_mem_at (C : RayCopy c q) {n : ℕ} {x : ℂ} (hx : x ∈ C.para n) {k m : ℕ} (h : m + k ≤ n + 1) : (fc x)^[k] 0 ∈ (C.baseAt (C.mem_W hx)).domain m := by
  have h1 : (x, x) ∈ famDom C.Γ C.ρ n := (connectedComponentIn_subset _ _ hx).2
  have h2 : (0 : ℂ) ∈ (C.baseAt (C.mem_W hx)).domain (n + 1) := by
    rw [PuzzleBase.domain_succ, mem_preimage, fc_zero_eq]; exact h1
  have h3 : (0 : ℂ) ∈ (C.baseAt (C.mem_W hx)).domain (m + k) := antitone_nat_of_succ_le (fun m => (C.baseAt (C.mem_W hx)).domain_succ_subset m) h h2
  exact (C.baseAt (C.mem_W hx)).iterate_mem_domain h3

/-- The return time holds at the parameters of `P_n`. -/
lemma ret_at (C : RayCopy c q) (hq : 1 ≤ q) {n e : ℕ} (h : e + q ≤ n) {x : ℂ} (hx : x ∈ C.para n) : (fc x)^[q] 0 ∈ famPiece C.Γ C.ρ e x 0 := by
  have h1 := rel_const (e := e) (k := q - 1) C.fam.toGraphFamily C.pos (n := n) (by omega) (c₀ := x) (b := c) (by rw [C.para_eq hx]; exact C.self_mem_para n)
    (by rw [critF_eq_iterate, Nat.sub_add_cancel hq]; exact C.ret e)
  rwa [critF_eq_iterate, Nat.sub_add_cancel hq] at h1

/-- And no smaller time is a return, at the depth `M`. -/
lemma least_at (C : RayCopy c q) {M : ℕ} (hM : ∀ j, 1 ≤ j → j < q → (fc c)^[j] 0 ∉ C.base.piece M 0) {n : ℕ} (h : M + q ≤ n) {x : ℂ} (hx : x ∈ C.para n) {j : ℕ} (h1 : 1 ≤ j) (h2 : j < q) :
    (fc x)^[j] 0 ∉ famPiece C.Γ C.ρ M x 0 := fun h3 => hM j h1 h2 (by
  have h4 := rel_const (e := M) (k := j - 1) C.fam.toGraphFamily C.pos (n := n) (by omega) hx (by rw [critF_eq_iterate, Nat.sub_add_cancel h1]; exact h3)
  rwa [critF_eq_iterate, Nat.sub_add_cancel h1] at h4)

lemma piece_le (C : RayCopy c q) {x : ℂ} (hx : x ∈ C.W) {m n : ℕ} (h : m ≤ n) {z w : ℂ} (hw : w ∈ famPiece C.Γ C.ρ n x z) : w ∈ famPiece C.Γ C.ρ m x z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (C.baseAt hx).piece_mono (connectedComponentIn_nonempty_iff.1 ⟨_, hw⟩) hw

lemma iterate_piece (C : RayCopy c q) {x : ℂ} (hx : x ∈ C.W) {n : ℕ} : ∀ (k : ℕ) {z w : ℂ}, w ∈ famPiece C.Γ C.ρ (n + k) x z → (fc x)^[k] w ∈ famPiece C.Γ C.ρ n x ((fc x)^[k] z) := by
  intro k
  induction k with
  | zero => exact fun h => h
  | succ k ih =>
    intro z w h
    have hz : z ∈ (C.baseAt hx).domain (n + k + 1) := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine ih ?_
    show _ ∈ (C.baseAt hx).piece (n + k) _
    rw [← (C.baseAt hx).image_piece_succ hz]; exact mem_image_of_mem _ h

lemma piece_eq (C : RayCopy c q) {x : ℂ} {n : ℕ} {z w : ℂ} (h : w ∈ famPiece C.Γ C.ρ n x z) : famPiece C.Γ C.ρ n x w = famPiece C.Γ C.ρ n x z := (connectedComponentIn_eq h).symm

/-- The multiples of `q` are returns. -/
lemma ret_mul_at (C : RayCopy c q) (hq : 1 ≤ q) {n : ℕ} {x : ℂ} (hx : x ∈ C.para n) : ∀ (t e : ℕ), e + q * (t + 1) ≤ n → (fc x)^[q * t] 0 ∈ famPiece C.Γ C.ρ e x 0 := by
  intro t
  induction t with
  | zero => exact fun e he => mem_connectedComponentIn (C.orbit_mem_at hx (k := 0) (m := e) (by omega))
  | succ t ih =>
    intro e he
    have h1 := ih (e + q) (by rw [Nat.mul_succ q (t + 1)] at he; omega)
    have h2 := C.iterate_piece (C.mem_W hx) q h1
    rw [← Function.iterate_add_apply, show q + q * t = q * (t + 1) by ring, C.piece_eq (C.ret_at hq (by rw [Nat.mul_succ q (t + 1)] at he; omega) hx)] at h2
    exact h2

/-- **Different pieces.** -/
theorem not_mem_piece_add (C : RayCopy c q) (hq : 1 ≤ q) : ∃ N₀, ∀ a p m n : ℕ, 1 ≤ p → p < q → N₀ + q * (a + 3) ≤ m → m + a + p ≤ n → ∀ x ∈ C.para n,
    (fc x)^[a + p] 0 ∉ famPiece C.Γ C.ρ m x ((fc x)^[a] 0) := by
  obtain ⟨M, hM⟩ := C.exists_depth
  refine ⟨M + 1 + q, fun a p m n hp hpq hm hn x hx h => ?_⟩
  have hxW := C.mem_W hx
  -- a time `a + k = q t`
  obtain ⟨k, t, hk, hkt, ht⟩ : ∃ k t, k < q ∧ a + k = q * t ∧ t ≤ a + 1 := by
    refine ⟨q - 1 - (a + q - 1) % q, (a + q - 1) / q, by omega, ?_, ?_⟩
    · have h1 := Nat.div_add_mod (a + q - 1) q
      have h2 := Nat.mod_lt (a + q - 1) (by omega : 0 < q)
      omega
    · refine Nat.div_le_of_le_mul ?_
      have h1 : a ≤ q * a := Nat.le_mul_of_pos_left a hq
      rw [Nat.mul_add, Nat.mul_one]; omega
  have hb1 : q * (t + 1) ≤ q * (a + 2) := Nat.mul_le_mul_left q (by omega)
  have hb2 : q * (a + 3) = q * (a + 2) + q := by ring
  have h1 : (fc x)^[k] ((fc x)^[a + p] 0) ∈ famPiece C.Γ C.ρ (M + 1) x ((fc x)^[k] ((fc x)^[a] 0)) := C.iterate_piece hxW k (C.piece_le hxW (by omega) h)
  have h2 := C.ret_mul_at hq hx t (M + 1 + p) (by omega)
  have h3 := C.iterate_piece hxW p h2
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, show k + (a + p) = p + q * t by omega, show k + a = q * t by omega, C.piece_eq (C.piece_le hxW (by omega) h2)] at h1
  rw [← Function.iterate_add_apply] at h3
  -- so `f^p(0)` is in the critical piece
  refine C.least_at hM (n := n) (by omega) hx hp hpq ?_
  have h4 := C.piece_eq h3
  rw [C.piece_eq h1] at h4
  rw [h4]
  exact mem_connectedComponentIn (C.orbit_mem_at hx (by omega))

/-- **No ray of small period.** -/
theorem no_ray (C : RayCopy c q) (hc : c ∈ MandelbrotSet) (hq : 1 ≤ q) (l : ℕ) {p : ℕ} (hp : 1 ≤ p) (hpq : p < q) :
    ∃ n₀, ∀ n ≥ n₀, ∀ ξ r : ℝ, 1 < r → paraRay ξ r ∈ C.para n → ¬ ∃ k : ℤ, (2 : ℝ) ^ (l + p) * ξ = 2 ^ l * ξ + k := by
  obtain ⟨N₀, hN₀⟩ := C.not_mem_piece_add hq
  refine ⟨N₀ + q * (l + 1 + 3) + l + p + (l + 1 + p), fun n hn ξ r hr hP ⟨k, hk⟩ => ?_⟩
  set m := N₀ + q * (l + 1 + 3) with hm
  have h1 : dynRay c ξ r ∈ famPiece C.Γ C.ρ n c c := C.fam.toGraphFamily.ray_mem_famPiece C.rays C.pos hc hr hP
  have hr' := eG_lt_of_one_lt hc hr
  have e0 : c = (fc c)^[1] 0 := by rw [Function.iterate_one, fc_zero_eq]
  have key : ∀ j, m + j ≤ n → 2 ^ j * ξ ∈ C.angles m ((fc c)^[j + 1] 0) := fun j hj => by
    refine ⟨r ^ 2 ^ j, one_lt_pow₀ hr (by positivity), ?_⟩
    rw [← iterate_dynRay c j ξ r hr', Function.iterate_add_apply, ← e0]
    exact C.iterate_piece C.mem j (C.piece_le C.mem hj h1)
  have a1 := C.angles_add_int (key l (by omega)) k
  have a2 := key (l + p) (by omega)
  rw [← hk] at a1
  have hL : 0 < C.ρ / 2 ^ m := div_pos C.pos (by positivity)
  obtain ⟨s, s1, s2⟩ := exists_between (Real.one_lt_exp_iff.2 hL)
  have b1 := C.ray_mem hc a1 s1 s2
  have b2 := C.ray_mem hc a2 s1 s2
  refine hN₀ (l + 1) p m (m + (l + 1) + p) hp hpq le_rfl le_rfl c (C.self_mem_para _) ?_
  have e1 : famPiece C.Γ C.ρ m c ((fc c)^[l + 1] 0) = famPiece C.Γ C.ρ m c ((fc c)^[l + p + 1] 0) := (C.piece_eq b1).symm.trans (C.piece_eq b2)
  rw [e1, show l + 1 + p = l + p + 1 by ring]
  exact mem_connectedComponentIn (C.orbit_mem m (l + p))

section system

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {p : ℕ}

/-- **The orbit of the critical piece is off the graphs of small period.** -/
theorem not_mem_graph (C : RayCopy c q) (hq : 1 ≤ q) (hp : 1 ≤ p) (hpq : p < q) (hper : ∀ i, σ^[p] i = i) :
    ∀ N, ∃ m₀, ∀ m ≥ m₀, ∀ n ≥ m, ∀ x ∈ C.para n, x ∈ MandelbrotSet → (∃ E A, RaySystem x σ θ E A) → ∀ z ∈ famPiece C.Γ C.ρ m x 0, (fc x)^[N] z ∉ sysGraph σ θ x := by
  intro N
  obtain ⟨N₀, hN₀⟩ := C.not_mem_piece_add hq
  refine ⟨N₀ + q * (N + 3) + p + N, fun m hm n hn x hx hxM ⟨E, A, h⟩ z hz hg => ?_⟩
  have hxW := C.mem_W hx
  set m₁ := N₀ + q * (N + 3) with hm₁
  have hG : eG x = 1 := exp_green_zero_of_mem hxM
  have h1 : (fc x)^[N] z ∈ famPiece C.Γ C.ρ (m₁ + p) x ((fc x)^[N] 0) := C.iterate_piece hxW N (C.piece_le hxW hm hz)
  have h2 : (fc x)^[p] ((fc x)^[N] z) ∈ famPiece C.Γ C.ρ m₁ x ((fc x)^[p] ((fc x)^[N] 0)) := C.iterate_piece hxW p h1
  -- the image under `f^p` is in the same piece
  have h3 : (fc x)^[p] ((fc x)^[N] z) ∈ famPiece C.Γ C.ρ m₁ x ((fc x)^[N] z) := by
    have hdom : (x, (fc x)^[N] z) ∈ famDom C.Γ C.ρ (m₁ + p) := connectedComponentIn_subset {w | (x, w) ∈ famDom C.Γ C.ρ (m₁ + p)} _ h1
    have hdom1 : (x, (fc x)^[N] z) ∈ famDom C.Γ C.ρ m₁ := (C.baseAt hxW).domain_mono hdom
    rw [h.graph_eq] at hg
    obtain ⟨i, e | ⟨s, hs, e⟩⟩ := hg
    · have h4 : ∀ n, (fc x)^[n] (A i) = A (σ^[n] i) := fun n => by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, h.fixed, Function.iterate_succ_apply']
      rw [e, h4, hper, ← e]
      exact mem_connectedComponentIn hdom1
    · have hs' : eG x < s := by rw [hG]; exact hs
      have h5 : (fc x)^[p] (E i s) = E i (s ^ 2 ^ p) := by rw [h.iterate p i hs, hper]
      have hs2 : 1 < s ^ 2 ^ p := one_lt_pow₀ hs (by positivity)
      have hs2' : eG x < s ^ 2 ^ p := by rw [hG]; exact hs2
      rw [e, h.eq i s hs'] at hdom hdom1
      obtain ⟨b1, -⟩ := (C.fam.toGraphFamily.dynRay_mem_iff hxW hs').1 hdom
      obtain ⟨b2, b3⟩ := (C.fam.toGraphFamily.dynRay_mem_iff hxW hs').1 hdom1
      rw [e, h5, h.eq i s hs', h.eq i _ hs2']
      refine C.fam.ray_piece hxW b3 hs' hs2' b2 ?_
      have h6 : Real.exp (C.ρ / 2 ^ (m₁ + p)) ^ 2 ^ p = Real.exp (C.ρ / 2 ^ m₁) := by
        rw [← Real.exp_nat_mul]; congr 1; rw [pow_add]; push_cast; field_simp
      rw [← h6]
      exact pow_lt_pow_left₀ b1 (by linarith) (by positivity)
  refine hN₀ N p m₁ n hp hpq le_rfl (by omega) x hx ?_
  have e1 : famPiece C.Γ C.ρ m₁ x ((fc x)^[N] 0) = famPiece C.Γ C.ρ m₁ x ((fc x)^[p] ((fc x)^[N] 0)) := by
    rw [← C.piece_eq (C.piece_le hxW (Nat.le_add_right m₁ p) h1), ← C.piece_eq h2, C.piece_eq h3]
  rw [e1, ← Function.iterate_add_apply, add_comm p N]
  exact mem_connectedComponentIn (C.orbit_mem_at hx (by omega))

/-- **A deep parameter piece of the copy is in the parameter domain of a system of rays of small period.** -/
theorem subset_famParaDom (C : RayCopy c q) (hc : c ∈ MandelbrotSet) (hq : 1 ≤ q) (hp : 1 ≤ p) (hpq : p < q) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hper : ∀ i, σ^[p] i = i)
    {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ∀ W, GraphFamily W (sysGraph σ θ) (SysAngle θ) → (∀ x ∈ W, ∃ E A, RaySystem x σ θ E A) → RayConvex W p → (C.para n ∩ W).Nonempty → C.para n ⊆ famParaDom (sysGraph σ θ) ρ W N := by
  obtain ⟨n₁, h₁⟩ := C.no_ray hc hq 0 hp hpq
  obtain ⟨n₂, h₂⟩ := C.no_ray hc hq N hp hpq
  obtain ⟨m₀, h₃⟩ := C.not_mem_graph hq hp hpq (θ := θ) hper (N + 1)
  obtain ⟨n₃, h₄⟩ := pow_unbounded_of_one_lt (2 ^ N * C.ρ / ρ) (one_lt_two (α := ℝ))
  refine ⟨max (max n₁ n₂) (max m₀ n₃), fun n hn W F hsys hW hne => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  have hsub : C.para n ⊆ W := hW _ (C.isOpen_para n) isPreconnected_connectedComponentIn hne fun ξ r hr hP => by
    simpa using h₁ n hn.1.1 ξ r hr hP
  intro z hz
  refine ⟨hsub hz, ?_⟩
  by_cases hzM : z ∈ MandelbrotSet
  · refine ⟨?_, ?_⟩
    · show green_function z ((fc z)^[N] z) < ρ
      rw [PuzzleBase.green_iterate, show green_function z z = 0 from greenM_eq_zero_iff.2 hzM, mul_zero]; exact hρ
    · have h5 := h₃ n hn.2.1 n le_rfl z hz hzM (hsys z (hsub hz)) 0 (mem_connectedComponentIn (C.orbit_mem_at hz (k := 0) (m := n) (by omega)))
      rwa [Function.iterate_succ_apply, fc_zero_eq] at h5
  · obtain ⟨ξ, r, hr, rfl⟩ := exists_eq_paraRay hzM
    have h6 := ((C.fam.toGraphFamily.paraRay_mem_famParaDom_iff hr (C.mem_W hz)).1 (connectedComponentIn_subset _ _ hz)).1
    refine ((F.paraRay_mem_famParaDom_iff hr (hsub hz)).2 ⟨?_, fun ⟨j, k, e⟩ => ?_⟩).2
    · have h7 : (2 : ℝ) ^ n₃ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn.2.2
      have h₄' := h₄
      rw [div_lt_iff₀ hρ] at h₄'
      have h8 := Real.log_pos hr
      have h9 : (0 : ℝ) < 2 ^ N := by positivity
      have h10 : 2 ^ N * (2 ^ n * Real.log r) < 2 ^ N * C.ρ := mul_lt_mul_of_pos_left h6 h9
      have h11 : 2 ^ N * C.ρ < 2 ^ n * ρ := h₄'.trans_le (mul_le_mul_of_nonneg_right h7 hρ.le)
      have h12 : (0 : ℝ) < 2 ^ n := by positivity
      by_contra hcon
      push Not at hcon
      nlinarith [mul_le_mul_of_nonneg_left hcon h12.le]
    · refine h₂ n hn.1.2 ξ r hr hz ?_
      obtain ⟨k', hk'⟩ := angle_iterate hθ p j
      rw [hper] at hk'
      refine ⟨2 ^ p * k - k - k', ?_⟩
      have e' : (2 : ℝ) ^ N * ξ = θ j + k := e
      rw [pow_add, mul_comm ((2 : ℝ) ^ N), mul_assoc, e']; push_cast; linear_combination -hk'

/-- **It is in one parameter piece.** -/
theorem subset_famParaPiece (C : RayCopy c q) (hc : c ∈ MandelbrotSet) (hq : 1 ≤ q) (hp : 1 ≤ p) (hpq : p < q) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hper : ∀ i, σ^[p] i = i)
    {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    ∃ n₀, ∀ n ≥ n₀, ∀ W, GraphFamily W (sysGraph σ θ) (SysAngle θ) → (∀ x ∈ W, ∃ E A, RaySystem x σ θ E A) → RayConvex W p → (C.para n ∩ W).Nonempty → ∀ x ∈ C.para n,
      C.para n ⊆ famParaPiece (sysGraph σ θ) ρ W N x := by
  obtain ⟨n₀, h⟩ := C.subset_famParaDom hc hq hp hpq hθ hper hρ N
  exact ⟨n₀, fun n hn W F h1 h2 h3 x hx => isPreconnected_connectedComponentIn.subset_connectedComponentIn hx (h n hn W F h1 h2 h3)⟩

end system

end RayCopy

end

end MLC.Quadratic
