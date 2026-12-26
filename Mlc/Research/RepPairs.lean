import Mlc.Research.OddNest

/-!
# Pairs of rays that fall on a repelling cycle, and the points of a parabolic cycle

A *repelling pair* (`RepPair c a b v`) is a pair of rational rays `a < b < a + 1` that land together at `v`, and `v` falls on a repelling cycle. A point of `K`
that does not fall on a repelling cycle is *regular* (`Reg c x`). `RegPt c y` says that `0` and `y` are regular; the results on pairs need only this.

* `RepPair.not_reg`: `v` is not regular, so each regular point is on exactly one side of the pair.
* `ParaPt.regPt`: let `f_c`, `c ∈ M`, have a parabolic point `y`: `f^N(y) = y` with the multiplier `1`. `InBasin c y N x` says that the orbit of `x` converges to
  the cycle of `y` along an arithmetic progression; this holds for `0`, `c` and the points of the cycle. Such points are regular.
* **`exists_value_point`**: there is one point `ζ` of the cycle that no repelling pair separates from `c`.
* `RepPair.lift`: a pair with `c` not on its side `(a, b)` lifts to the pair `a/2`, `b/2`; `RepPair.side_lift`, `RepPair.side_map`: the sides under `f`.
* `pos_cases`: the six positions of two pairs of angles. `RepPair.split`: if a pair separates two points of a side of another pair, then a pair whose side is
  inside that side separates them.

By hand: the statements are classical facts on puzzle pieces; no source was used. No improvement on the literature.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c y x p : ℂ} {N : ℕ} {a b e f : ℝ} {u v w : ℂ}

/-! ## The basin -/

/-- `y` is a fixed point of `f^N` with the multiplier `1`. -/
structure ParaPt (c y : ℂ) (N : ℕ) : Prop where
  pos : 1 ≤ N
  fix : (fc c)^[N] y = y
  mult : deriv ((fc c)^[N]) y = 1

/-- The orbit of `x` converges to the cycle of `y` along an arithmetic progression. -/
def InBasin (c y : ℂ) (N : ℕ) (x : ℂ) : Prop := ∃ j e : ℕ, Tendsto (fun t : ℕ => (fc c)^[j + N * t] x) atTop (𝓝 ((fc c)^[e] y))

lemma InBasin.iterate (h : InBasin c y N x) (i : ℕ) : InBasin c y N ((fc c)^[i] x) := by
  obtain ⟨j, e, h⟩ := h
  refine ⟨j, i + e, ?_⟩
  rw [Function.iterate_add_apply]
  refine (((continuous_iterate_fc c i).tendsto _).comp h).congr fun t => ?_
  simp only [Function.comp_apply]
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]

lemma InBasin.of_iterate {i : ℕ} (h : InBasin c y N ((fc c)^[i] x)) : InBasin c y N x := by
  obtain ⟨j, e, h⟩ := h
  refine ⟨j + i, e, h.congr fun t => ?_⟩
  rw [← Function.iterate_add_apply]; congr 1; omega

lemma ParaPt.inBasin (P : ParaPt c y N) (i : ℕ) : InBasin c y N ((fc c)^[i] y) := by
  refine InBasin.iterate ⟨0, 0, ?_⟩ i
  have : ∀ t, (fc c)^[0 + N * t] y = y := fun t => by rw [zero_add, Function.iterate_mul]; exact Function.iterate_fixed P.fix t
  simp only [this]; exact tendsto_const_nhds

lemma ParaPt.inBasin_value (P : ParaPt c y N) : InBasin c y N c := by
  obtain ⟨H, -, -, h, -, B⟩ := exists_connected_value P.pos P.fix P.mult
  exact B c h

lemma ParaPt.inBasin_zero (P : ParaPt c y N) : InBasin c y N 0 :=
  InBasin.of_iterate (i := 1) (by simpa [fc_zero_eq] using P.inBasin_value)

lemma InBasin.mem_K (h : InBasin c y N x) (P : ParaPt c y N) : x ∈ K c := by
  obtain ⟨j, e, h⟩ := h
  have hy : green_function c ((fc c)^[e] y) = 0 := by
    have h1 := green_iterate c N ((fc c)^[e] y)
    rw [iterate_cycle P.fix e] at h1
    have h2 : (2 : ℝ) ≤ 2 ^ N := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) P.pos
    have h3 := green_function_nonneg c ((fc c)^[e] y)
    nlinarith
  have h1 : Tendsto (fun t : ℕ => green_function c ((fc c)^[j + N * t] x)) atTop (𝓝 0) := by
    rw [← hy]; exact ((continuous_green_function c).tendsto _).comp h
  have h2 : green_function c x ≤ 0 := ge_of_tendsto' h1 fun t => by
    rw [green_iterate]
    exact le_mul_of_one_le_left (green_function_nonneg c x) (one_le_pow₀ (by norm_num))
  exact (green_function_eq_zero_iff_mem_K c x).1 (le_antisymm h2 (green_function_nonneg c x))

/-! ## Regular points -/

/-- The point `x ∈ K` does not fall on a repelling cycle. -/
def Reg (c x : ℂ) : Prop := x ∈ K c ∧ ∀ i q, 1 ≤ q → (fc c)^[q] ((fc c)^[i] x) = (fc c)^[i] x → ¬ 1 < ‖deriv ((fc c)^[q]) ((fc c)^[i] x)‖

lemma mem_K_iterate_iff (i : ℕ) : (fc c)^[i] x ∈ K c ↔ x ∈ K c := by
  rw [← green_function_eq_zero_iff_mem_K, ← green_function_eq_zero_iff_mem_K, green_iterate]
  simp

lemma Reg.iterate (h : Reg c x) (i : ℕ) : Reg c ((fc c)^[i] x) :=
  ⟨(mem_K_iterate_iff i).2 h.1, fun j q hq h1 h2 => by
    rw [← Function.iterate_add_apply (fc c) j i x] at h1 h2; exact h.2 (j + i) q hq h1 h2⟩

lemma Reg.of_iterate {i : ℕ} (h : Reg c ((fc c)^[i] x)) : Reg c x :=
  ⟨(mem_K_iterate_iff i).1 h.1, fun j q hq h1 h2 => by
    have e : (fc c)^[j] ((fc c)^[i] x) = (fc c)^[i] ((fc c)^[j] x) := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
    refine h.2 j q hq ?_ ?_
    · rw [e]; exact iterate_cycle h1 i
    · rw [e, deriv_iterate_cycle hq h1 (norm_pos_iff.1 (by linarith))]; exact h2⟩

/-- The points `0` and `y` are regular. -/
structure RegPt (c y : ℂ) : Prop where
  zero : Reg c 0
  pt : Reg c y

lemma RegPt.reg (P : RegPt c y) (i : ℕ) : Reg c ((fc c)^[i] y) := P.pt.iterate i

lemma RegPt.value (P : RegPt c y) : Reg c c := by simpa [fc_zero_eq] using P.zero.iterate 1

/-- The points of the parabolic basin are regular. -/
theorem InBasin.reg (P : ParaPt c y N) (h : InBasin c y N x) : Reg c x := by
  refine ⟨h.mem_K P, fun k q hq hfix hrep => ?_⟩
  set α := (fc c)^[k] x with hα
  have h0 : deriv ((fc c)^[q]) α ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨j, i, h⟩ := h.iterate k
  have hsub : Tendsto (fun s : ℕ => q * s) atTop atTop := tendsto_id.const_mul_atTop' (by omega)
  have h1 := (h.comp hsub).congr (f₂ := fun _ => (fc c)^[j] α) fun s => by
    simp only [Function.comp_apply]
    rw [Function.iterate_add_apply, show N * (q * s) = q * (N * s) by ring, Function.iterate_mul, Function.iterate_fixed hfix]
  have h2 : (fc c)^[j] α = (fc c)^[i] y := tendsto_nhds_unique tendsto_const_nhds h1
  have h3 : deriv ((fc c)^[q * N]) ((fc c)^[j] α) = deriv ((fc c)^[q]) α ^ N := by
    rw [norm_deriv_iterate_mul (iterate_cycle hfix j), deriv_iterate_cycle hq hfix h0]
  have h4 : deriv ((fc c)^[N * q]) ((fc c)^[i] y) = 1 := by
    rw [norm_deriv_iterate_mul (iterate_cycle P.fix i), deriv_iterate_cycle P.pos P.fix (by rw [P.mult]; exact one_ne_zero), P.mult, one_pow]
  rw [h2, mul_comm q N, h4] at h3
  have h5 := one_lt_pow₀ hrep (show N ≠ 0 by have := P.pos; omega)
  rw [← norm_pow, ← h3, norm_one] at h5
  exact lt_irrefl _ h5

lemma ParaPt.regPt (P : ParaPt c y N) : RegPt c y := ⟨P.inBasin_zero.reg P, (P.inBasin 0).reg P⟩

/-! ## Repelling pairs -/

/-- The rational rays `a < b < a + 1` land together at `v`, which falls on a repelling cycle. -/
structure RepPair (c : ℂ) (a b : ℝ) (v : ℂ) : Prop where
  lt : a < b
  len : b < a + 1
  left : Lands c a v
  right : Lands c b v
  rep : ∃ (k p : ℕ) (m m' : ℤ), 1 ≤ p ∧ (2 : ℝ) ^ p * (2 ^ k * a) = 2 ^ k * a + m ∧ (2 : ℝ) ^ p * (2 ^ k * b) = 2 ^ k * b + m' ∧
    1 < ‖deriv ((fc c)^[p]) ((fc c)^[k] v)‖

namespace RepPair

variable (hc : c ∈ MandelbrotSet) (P : RegPt c y) (R : RepPair c a b v) (Q : RepPair c e f u)

include hc P R

omit P in
/-- The landing point is not regular. -/
theorem not_reg : ¬ Reg c v := by
  intro h
  obtain ⟨k, q, m, m', hq, hm, -, hrep⟩ := R.rep
  exact h.2 k q hq (iterate_fixed_of_landing hc hm (R.left.iterate hc k)) hrep

lemma iterate_ne_zero (i : ℕ) : (fc c)^[i] v ≠ 0 := fun h => R.not_reg hc (Reg.of_iterate (i := i) (h ▸ P.zero))

lemma iterate_ne_value (i : ℕ) : (fc c)^[i] v ≠ c := fun h => R.not_reg hc (Reg.of_iterate (i := i) (by rw [h]; exact P.value))

omit P in
lemma not_mem_graph (hx : Reg c x) : x ∉ rayGraph (psiU c) a b v := fun h =>
  R.not_reg hc (rayGraph_inter_K hc h hx.1 ▸ hx)

omit P in
/-- Each regular point is on one of the two sides. -/
lemma side_or (hx : Reg c x) : PtSide (psiU c) a b v x ∨ PtSide (psiU c) b (a + 1) v x :=
  side_or_opposite hc R.lt R.len R.left R.right (R.not_mem_graph hc hx)

omit P in
lemma not_both (h : PtSide (psiU c) a b v x) : ¬ PtSide (psiU c) b (a + 1) v x := not_side_opposite hc R.lt R.len R.left R.right h

omit hc P in
/-- The opposite pair. -/
lemma opp : RepPair c b (a + 1) v := by
  obtain ⟨k, p, m, m', hp, hm, hm', hr⟩ := R.rep
  refine ⟨R.len, by linarith [R.lt], R.right, R.left.add_one, k, p, m', m + 2 ^ p * 2 ^ k - 2 ^ k, hp, hm', ?_, hr⟩
  push_cast; linear_combination hm

omit hc P in
lemma add_int (l : ℤ) : RepPair c (a + l) (b + l) v := by
  obtain ⟨k, p, m, m', hp, hm, hm', hr⟩ := R.rep
  refine ⟨by linarith [R.lt], by linarith [R.len], R.left.add_int l, R.right.add_int l, k, p, m + (2 ^ p * 2 ^ k - 2 ^ k) * l,
    m' + (2 ^ p * 2 ^ k - 2 ^ k) * l, hp, ?_, ?_, hr⟩
  · push_cast; linear_combination hm
  · push_cast; linear_combination hm'

omit P in
/-- The pair at the opposite point. -/
lemma neg : RepPair c (a + 1 / 2) (b + 1 / 2) (-v) := by
  obtain ⟨k, p, m, m', hp, hm, hm', hr⟩ := R.rep
  have hfix := iterate_fixed_of_landing hc hm (R.left.iterate hc k)
  have e : (fc c)^[k + 1] (-v) = fc c ((fc c)^[k] v) := by
    rw [← Function.iterate_succ_apply' (fc c) k v, Function.iterate_succ_apply, Function.iterate_succ_apply]; congr 1; rw [fc_eq, fc_eq, neg_sq]
  refine ⟨by linarith [R.lt], by linarith [R.len], R.left.add_half hc, R.right.add_half hc, k + 1, p, 2 * m + (2 ^ p * 2 ^ k - 2 ^ k),
    2 * m' + (2 ^ p * 2 ^ k - 2 ^ k), hp, ?_, ?_, ?_⟩
  · push_cast; rw [pow_succ]; linear_combination 2 * hm
  · push_cast; rw [pow_succ]; linear_combination 2 * hm'
  · rw [e, show fc c ((fc c)^[k] v) = (fc c)^[1] ((fc c)^[k] v) from rfl, deriv_iterate_cycle hp hfix (norm_pos_iff.1 (by linarith))]; exact hr

omit P in
/-- The image pair of a short pair. -/
lemma double (h : b < a + 1 / 2) : RepPair c (2 * a) (2 * b) (fc c v) := by
  obtain ⟨k, p, m, m', hp, hm, hm', hr⟩ := R.rep
  have hfix := iterate_fixed_of_landing hc hm (R.left.iterate hc k)
  refine ⟨by linarith [R.lt], by linarith, tendsto_dynRay_double hc R.left, tendsto_dynRay_double hc R.right, k, p, 2 * m, 2 * m', hp, ?_, ?_, ?_⟩
  · push_cast; linear_combination 2 * hm
  · push_cast; linear_combination 2 * hm'
  · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', show fc c ((fc c)^[k] v) = (fc c)^[1] ((fc c)^[k] v) from rfl,
      deriv_iterate_cycle hp hfix (norm_pos_iff.1 (by linarith))]
    exact hr

/-- **The lift of a pair** with `c` not on its side `(a, b)`. -/
theorem lift (h : ¬ PtSide (psiU c) a b v c) : ∃ w, RepPair c (a / 2) (b / 2) w ∧ fc c w = v := by
  obtain ⟨k, p, m, m', hp, hm, hm', hr⟩ := R.rep
  have hs := (R.side_or hc P.value).resolve_left h
  have e1 : (2 : ℝ) ^ p * (2 ^ (k + 1) * (a / 2)) = 2 ^ (k + 1) * (a / 2) + m := by rw [pow_succ]; linear_combination hm
  have e2 : (2 : ℝ) ^ p * (2 ^ (k + 1) * (b / 2)) = 2 ^ (k + 1) * (b / 2) + m' := by rw [pow_succ]; linear_combination hm'
  have ea : 2 * (a / 2) = a := by ring
  have eb : 2 * (b / 2) = b := by ring
  obtain ⟨w, h1, h2⟩ := exists_land_together_of_double hc (by linarith [R.lt] : a / 2 < b / 2) hp e1 e2 (by
    rw [ea, eb]; exact sideIn_iff_ptSide.2 ⟨v, tendsto_extRay_of_dynRay R.right, tendsto_extRay_of_dynRay R.left.add_one, hs⟩)
  have h3 : fc c w = v := tendsto_nhds_unique (tendsto_dynRay_double hc h1) (by rw [ea]; exact R.left)
  exact ⟨w, ⟨by linarith [R.lt], by linarith [R.len], h1, h2, k + 1, p, m, m', hp, e1, e2, by rw [Function.iterate_succ_apply, h3]; exact hr⟩, h3⟩

omit P in
/-- `f` maps the side of a short pair into the side of the image pair. -/
lemma side_map (h : b < a + 1 / 2) (hx : PtSide (psiU c) a b v x) : PtSide (psiU c) (2 * a) (2 * b) (fc c v) (fc c x) := by
  have h1 := image_fc_ptSide (isInvBottcher_psiU hc) hc R.lt h (tendsto_extRay_of_dynRay R.left) (tendsto_extRay_of_dynRay R.right)
  have h2 : fc c x ∈ fc c '' {p | PtSide (psiU c) a b v p} := ⟨x, hx, rfl⟩
  rw [h1] at h2; exact h2

omit P in
lemma side_lift (h : b < a + 1 / 2) (hx : PtSide (psiU c) (2 * a) (2 * b) (fc c v) (fc c x)) :
    PtSide (psiU c) a b v x ∨ PtSide (psiU c) a b v (-x) := by
  have h1 := image_fc_ptSide (isInvBottcher_psiU hc) hc R.lt h (tendsto_extRay_of_dynRay R.left) (tendsto_extRay_of_dynRay R.right)
  have h2 : fc c x ∈ {p | PtSide (psiU c) (2 * a) (2 * b) (fc c v) p} := hx
  rw [← h1] at h2
  obtain ⟨z, hz, e⟩ := h2
  rcases fc_eq_fc_iff.1 e with rfl | rfl
  · exact Or.inl hz
  · exact Or.inr hz

omit P R in
/-- **The two lifts of a side.** -/
lemma side_half_iff (L : RepPair c (a / 2) (b / 2) w) (hw : fc c w = v) (h : b < a + 1) : PtSide (psiU c) a b v (fc c x) ↔
    PtSide (psiU c) (a / 2) (b / 2) w x ∨ PtSide (psiU c) (a / 2 + 1 / 2) (b / 2 + 1 / 2) (-w) x := by
  have hl : b / 2 < a / 2 + 1 / 2 := by linarith
  have hψ := isInvBottcher_psiU hc
  have e : ∀ z, PtSide (psiU c) (2 * (a / 2)) (2 * (b / 2)) (fc c w) z ↔ PtSide (psiU c) a b v z := fun z => by
    rw [hw, show 2 * (a / 2) = a by ring, show 2 * (b / 2) = b by ring]
  have en : PtSide (psiU c) (a / 2 + 1 / 2) (b / 2 + 1 / 2) (-w) x ↔ PtSide (psiU c) (a / 2) (b / 2) w (-x) := by
    constructor <;> intro h
    · have h4 := (h.neg hψ hc).add_int (-1)
      push_cast at h4
      rwa [neg_neg, show a / 2 + 1 / 2 + 1 / 2 + -1 = a / 2 by ring, show b / 2 + 1 / 2 + 1 / 2 + -1 = b / 2 by ring] at h4
    · simpa using h.neg hψ hc
  rw [en, ← e]
  refine ⟨L.side_lift hc hl, fun h => h.elim (L.side_map hc hl) fun h => ?_⟩
  have := L.side_map hc hl h
  rwa [show fc c (-x) = fc c x by rw [fc_eq, fc_eq, neg_sq]] at this

omit P in
lemma not_neg (h : b < a + 1 / 2) (hx : PtSide (psiU c) a b v x) : ¬ PtSide (psiU c) a b v (-x) :=
  PtSide.not_neg_of_lt (isInvBottcher_psiU hc) hc h (tendsto_extRay_of_dynRay R.left) (tendsto_extRay_of_dynRay R.right) hx

include Q in
omit P in
lemma mono (h1 : e ≤ a) (h2 : b ≤ f) (hx : PtSide (psiU c) a b v x) : PtSide (psiU c) e f u x :=
  hx.mono_of_le hc h1 R.lt h2 Q.len R.left R.right Q.left Q.right

omit P in
/-- No repelling pair separates two points of a connected set of regular points. -/
lemma side_of_connected {H : Set ℂ} (hH : IsPreconnected H) (hB : ∀ x ∈ H, Reg c x) {x x' : ℂ} (hx : x ∈ H) (hx' : x' ∈ H)
    (hs : PtSide (psiU c) a b v x) : PtSide (psiU c) a b v x' := by
  have h1 := isOpen_sideSet hc R.lt R.len R.left R.right
  have h2 := isOpen_sideSet hc R.opp.lt R.opp.len R.opp.left R.opp.right
  exact hH.subset_left_of_subset_union h1 h2 (disjoint_left.2 fun z h3 h4 => R.not_both hc h3 h4) (fun z hz => R.side_or hc (hB z hz)) ⟨x, hx, hs⟩ hx'

end RepPair

/-- **The point of the cycle at the critical value**: no repelling pair separates it from `c`. -/
theorem exists_value_point (hc : c ∈ MandelbrotSet) (P : ParaPt c y N) :
    ∃ i : ℕ, ∀ a b v, RepPair c a b v → (PtSide (psiU c) a b v c ↔ PtSide (psiU c) a b v ((fc c)^[i] y)) := by
  obtain ⟨H, i, hH, hcH, hi, hB⟩ := exists_connected_value P.pos P.fix P.mult
  have h1 : IsPreconnected (insert ((fc c)^[i] y) H) := hH.subset_closure (subset_insert _ _) (insert_subset hi subset_closure)
  have h2 : ∀ x ∈ insert ((fc c)^[i] y) H, Reg c x := by
    rintro x (rfl | hx)
    · exact (P.inBasin i).reg P
    · exact InBasin.reg P (hB x hx)
  exact ⟨i, fun a b v R => ⟨R.side_of_connected hc h1 h2 (Or.inr hcH) (Or.inl rfl), R.side_of_connected hc h1 h2 (Or.inl rfl) (Or.inr hcH)⟩⟩

/-! ## The position of two pairs -/

/-- The positions of an arc `(e, f)` with respect to `(a, b)`, modulo `1`: one of the arcs `(e, f)`, `(f - 1, e)` is inside one of the arcs `(a, b)`,
`(b, a + 1)`, or the pairs are linked. -/
lemma pos_cases (a b e f : ℝ) : ∃ k : ℤ, (a ≤ e + k ∧ f + k ≤ b) ∨ (a ≤ f + k - 1 ∧ e + k ≤ b) ∨
    (b ≤ e + k ∧ f + k ≤ a + 1) ∨ (b ≤ f + k - 1 ∧ e + k ≤ a + 1) ∨ (a < e + k ∧ e + k < b ∧ b < f + k ∧ f + k < a + 1) ∨
    (b < e + k ∧ e + k < a + 1 ∧ a < f + k - 1 ∧ f + k - 1 < b) := by
  obtain ⟨k, k1, k2⟩ : ∃ k : ℤ, a < e + k ∧ e + k ≤ a + 1 := by
    refine ⟨⌊a - e⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (a - e), Int.floor_le (a - e)]
  by_cases g1 : e + k ≤ b
  · refine ⟨k, ?_⟩
    by_cases g2 : f + k ≤ b
    · exact Or.inl ⟨k1.le, g2⟩
    by_cases g3 : a + 1 ≤ f + k
    · exact Or.inr (Or.inl ⟨by linarith, g1⟩)
    rcases g1.eq_or_lt with g1 | g1
    · exact Or.inr (Or.inr (Or.inl ⟨g1.ge, by linarith⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k1, g1, by linarith, by linarith⟩))))
  by_cases g2 : f + k ≤ a + 1
  · exact ⟨k, Or.inr (Or.inr (Or.inl ⟨by linarith, g2⟩))⟩
  by_cases g3 : b ≤ f + k - 1
  · exact ⟨k, Or.inr (Or.inr (Or.inr (Or.inl ⟨g3, k2⟩)))⟩
  rcases k2.eq_or_lt with k2 | k2
  · exact ⟨k - 1, Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  · exact ⟨k, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, k2, by linarith, by linarith⟩))))⟩

namespace RepPair

/-- Linked pairs land at one point. -/
lemma eq_of_linked (hc : c ∈ MandelbrotSet) (R : RepPair c a b v) (Q : RepPair c e f u) (h1 : a < e) (h2 : e < b) (h3 : b < f) (h4 : f < a + 1) :
    v = u := by
  by_contra hne
  obtain ⟨k, k1, k2⟩ := unlinked_of_lands hc hne R.left R.right Q.left Q.right R.len h1 h2
  have e1 : (k : ℝ) < 0 := by linarith
  have e2 : (-1 : ℝ) < k := by linarith
  have e1 : k < 0 := by exact_mod_cast e1
  have e2 : -1 < k := by exact_mod_cast e2
  omega

/-- The two parts of a side cut by a ray at the same point. -/
lemma cut (hc : c ∈ MandelbrotSet) (R : RepPair c a b v) (Q : RepPair c e f v) (h1 : a < e) (h2 : e < b) : RepPair c a e v ∧ RepPair c e b v := by
  obtain ⟨k, p, m, m', hp, hm, hm', hr⟩ := R.rep
  obtain ⟨k', p', l, l', hp', hl, hl', -⟩ := Q.rep
  have hfix := iterate_fixed_of_landing hc hm (R.left.iterate hc k)
  -- a common preperiod and period
  have key : ∀ {t : ℝ} {k p K q : ℕ} {m : ℤ}, (2 : ℝ) ^ p * (2 ^ k * t) = 2 ^ k * t + m →
      ∃ l : ℤ, (2 : ℝ) ^ (p * q) * (2 ^ (K + k) * t) = 2 ^ (K + k) * t + l := by
    intro t k p K q m hm
    obtain ⟨j, hj⟩ := exists_period_mul (θ := 2 ^ k * t) ⟨m, hm⟩ q
    exact ⟨2 ^ K * j, by push_cast; rw [pow_add]; linear_combination (2 : ℝ) ^ K * hj⟩
  obtain ⟨j₁, e₁⟩ := key (K := k') (q := p') hm
  obtain ⟨j₂, e₂⟩ := key (K := k') (q := p') hm'
  obtain ⟨j₃, e₃⟩ := key (K := k) (q := p) hl
  rw [mul_comm p' p, add_comm k k'] at e₃
  have h3 : 1 < ‖deriv ((fc c)^[p * p']) ((fc c)^[k' + k] v)‖ := by
    rw [Function.iterate_add_apply, norm_deriv_iterate_mul (iterate_cycle hfix k'), deriv_iterate_cycle hp hfix (norm_pos_iff.1 (by linarith)), norm_pow]
    exact one_lt_pow₀ hr (by omega)
  have hpp : 1 ≤ p * p' := Nat.mul_pos hp hp'
  exact ⟨⟨h1, by linarith [R.len], R.left, Q.left, _, _, _, _, hpp, e₁, e₃, h3⟩, ⟨h2, by linarith [R.len], Q.left, R.right, _, _, _, _, hpp, e₃, e₂, h3⟩⟩

/-- A linked pair at the same point cuts the side. -/
lemma split_linked (hc : c ∈ MandelbrotSet) (R : RepPair c a b v) (Q : RepPair c e f u) {x x' : ℂ} (hx : Reg c x)
    (sx : PtSide (psiU c) a b v x) (qx : PtSide (psiU c) e f u x) (qx' : ¬ PtSide (psiU c) e f u x') (h1 : a < e) (h2 : e < b) (h3 : b < f) (h4 : f < a + 1) :
    PtSide (psiU c) e b v x ∧ ¬ PtSide (psiU c) e b v x' := by
  obtain rfl := eq_of_linked hc R Q h1 h2 h3 h4
  obtain ⟨R₁, R₂⟩ := R.cut hc Q h1 h2
  refine ⟨?_, fun h => qx' (R₂.mono hc Q le_rfl h3.le h)⟩
  refine (side_split hc h1 h2 R.len R.left Q.left R.right hx.1 sx).resolve_left fun h => ?_
  have h5 := (R₁.add_int 1).mono hc Q.opp (by push_cast; linarith) (by push_cast; linarith) (h.add_int 1)
  exact Q.not_both hc qx h5

/-- **Separation inside a side.** If a pair separates two points of the side `(a, b)`, a pair whose side is inside `(a, b)` separates them. -/
theorem split (hc : c ∈ MandelbrotSet) (R : RepPair c a b v) (Q : RepPair c e f u) {x x' : ℂ} (hx : Reg c x)
    (hx' : Reg c x') (sx : PtSide (psiU c) a b v x) (sx' : PtSide (psiU c) a b v x') (qx : PtSide (psiU c) e f u x)
    (qx' : ¬ PtSide (psiU c) e f u x') : ∃ a' b' v', RepPair c a' b' v' ∧ (∀ z, PtSide (psiU c) a' b' v' z → PtSide (psiU c) a b v z) ∧
      ((PtSide (psiU c) a' b' v' x ∧ ¬ PtSide (psiU c) a' b' v' x') ∨ (PtSide (psiU c) a' b' v' x' ∧ ¬ PtSide (psiU c) a' b' v' x)) := by
  obtain ⟨k, h⟩ := pos_cases a b e f
  have Q₁ := Q.add_int k
  have q₁ := qx.add_int k
  have q₁' : ¬ PtSide (psiU c) (e + k) (f + k) u x' := fun h => qx' (by
    have := h.add_int (-k); push_cast at this; simpa [add_assoc] using this)
  -- the opposite side
  have Q₂ : RepPair c (f + k - 1) (e + k) u := by
    have := Q₁.opp.add_int (-1); push_cast at this
    rwa [show e + (k : ℝ) + 1 + -1 = e + k by ring, ← sub_eq_add_neg] at this
  have q₂ : ∀ z, Reg c z → ¬ PtSide (psiU c) (e + k) (f + k) u z → PtSide (psiU c) (f + k - 1) (e + k) u z := fun z hz h => by
    have := ((Q₁.side_or hc hz).resolve_left h).add_int (-1); push_cast at this
    rwa [show e + (k : ℝ) + 1 + -1 = e + k by ring, ← sub_eq_add_neg] at this
  have q₃ : ∀ z, PtSide (psiU c) (e + k) (f + k) u z → ¬ PtSide (psiU c) (f + k - 1) (e + k) u z := fun z h1 h2 => by
    have := h2.add_int 1; push_cast at this; rw [sub_add_cancel] at this
    exact Q₁.not_both hc h1 this
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact ⟨_, _, _, Q₁, fun z => Q₁.mono hc R h1 h2, Or.inl ⟨q₁, q₁'⟩⟩
  · exact ⟨_, _, _, Q₂, fun z => Q₂.mono hc R h1 h2, Or.inr ⟨q₂ _ hx' q₁', q₃ _ q₁⟩⟩
  · exact (R.not_both hc sx (Q₁.mono hc R.opp h1 h2 q₁)).elim
  · exact (R.not_both hc sx' (Q₂.mono hc R.opp h1 h2 (q₂ _ hx' q₁'))).elim
  · obtain rfl := eq_of_linked hc R Q₁ h1 h2 h3 h4
    exact ⟨_, _, _, (R.cut hc Q₁ h1 h2).2, fun z => (R.cut hc Q₁ h1 h2).2.mono hc R h1.le le_rfl,
      Or.inl (split_linked hc R Q₁ hx sx q₁ q₁' h1 h2 h3 h4)⟩
  · obtain rfl := eq_of_linked hc R Q₂ h3 h4 h1 h2
    exact ⟨_, _, _, (R.cut hc Q₂ h3 h4).2, fun z => (R.cut hc Q₂ h3 h4).2.mono hc R h3.le le_rfl,
      Or.inr (split_linked hc R Q₂ hx' sx' (q₂ _ hx' q₁') (q₃ _ q₁) h3 h4 h1 h2)⟩

end RepPair

end

end MLC.Quadratic
