import Mlc.Foundations.FDynTwoLimits
import Mlc.Foundations.FDynRepelling
import Mlc.Research.PlaneRegions

/-!
# Two periodic rays that are limits of pairs of rays land together

Let `c ∈ M`, `n ≥ 1`, and let `θ ≤ θ'` be fixed by `n` doublings. Let `(a_k, b_k)` be pairs of rays that land together at `z_k`, with
`a_k ↗ θ`, `b_k ↘ θ'`, such that `n` doublings map the pair `k + 1` to the pair `k` (`PairNest`). Let `P_k` be the side `(a_k, b_k)`, and
`A = P_0 ∖ ⋂ cl P_k` (`PairNest.region`), an increasing union of the strips between the pair `0` and the pair `k`.

**`PairNest.limits_land_together`: if `c, f(c), …, f^{n-1}(c)` are not in `A` and `θ`, `θ'` land at repelling points `w`, `w'` of `f^n`, then
`w = w'`.**

Proof. The points outside a strip are in two closed connected unbounded sets, so `f^n` has an inverse branch `g` on `A`
(`exists_inverse_branch`), chosen such that it maps the ray `φ ∈ (a_0, a_1)` into the strip between the pairs `1` and `2`. Then
`g(A) ⊆ A`, as `g(A)` does not meet the pair `1`, and `g` of the strip `(0, k)` does not meet the pair `k + 1`. The branch maps the rays
between `a_0` and `θ` to each other (`g_left`); by continuity at `z_1` it maps `z_1` to `z_2`, so it does the same between `θ'` and `b_0`
(`g_right`). So `g^m` tends to `w` at a point near the ray `θ` and to `w'` at a point near the ray `θ'` (`exists_tendsto_rays`), and
`w ∉ A`. By `no_two_limits`, `w = w'`.

Nothing is assumed about the lengths of the pairs, and `f^n` need not be injective on `P_1`.
-/

open Complex Filter Topology Set Metric
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-! ## Rays under `f_c^n` -/

/-- The preimage of a ray point on the ray `(φ + m) / 2^n`. -/
lemma iterate_ray_div (hc : c ∈ MandelbrotSet) {n : ℕ} {m : ℤ} {φ φ' s : ℝ} (h : (2 : ℝ) ^ n * φ' = φ + m) (hs : 0 < s) :
    (fc c)^[n] (extRay (psiU c) φ' (s / 2 ^ n)) = extRay (psiU c) φ s := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [(isInvBottcher_psiU hc).iterate_extRay φ' (div_pos hs h2) n φ (-m) (by push_cast; linarith), mul_div_cancel₀ _ h2.ne']

lemma iterate_ray_ne_zero (hc : c ∈ MandelbrotSet) (φ : ℝ) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    (fc c)^[j] (extRay (psiU c) φ s) ≠ 0 := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  rw [(isInvBottcher_psiU hc).iterate_extRay φ hs j (2 ^ j * φ) 0 (by simp)]
  exact fun e => (isInvBottcher_psiU hc).extRay_not_mem _ (mul_pos h2 hs) (e ▸ zero_mem_K hc)

/-- **The pull-backs of a ray point near a repelling ray tend to its landing point.** -/
theorem exists_tendsto_rays (hc : c ∈ MandelbrotSet) {n : ℕ} {θ : ℝ} {m : ℤ} {w : ℂ} (hθ : (2 : ℝ) ^ n * θ = θ + m)
    (hw : Lands c θ w) (hrep : 1 < ‖deriv ((fc c)^[n]) w‖) :
    ∃ δ > 0, ∃ s > 0, ∀ φ, |φ - θ| ≤ δ →
      Tendsto (fun j : ℕ => extRay (psiU c) (θ + (φ - θ) / (2 ^ n) ^ j) (s / (2 ^ n) ^ j)) atTop (𝓝 w) := by
  have hψ := isInvBottcher_psiU hc
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h2' : (0 : ℝ) < 2 ^ n := by linarith
  obtain ⟨G, R, κ, B⟩ := exists_repelling_branch (iterate_fixed_of_landing hc hθ hw) hrep
  have hev := (tendsto_extRay_of_dynRay hw).eventually (ball_mem_nhds w B.hR)
  obtain ⟨s₁, hs₁, hball⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hev
  have hs₁ : 0 < s₁ := hs₁
  have hs : 0 < s₁ / 2 := half_pos hs₁
  have hsj : ∀ j : ℕ, 0 < s₁ / 2 / (2 ^ n) ^ j := fun j => by positivity
  have hθj : ∀ j : ℕ, extRay (psiU c) θ (s₁ / 2 / (2 ^ n) ^ j) ∈ ball w R := fun j =>
    hball ⟨hsj j, (div_le_self hs.le (one_le_pow₀ h2)).trans_lt (half_lt_self hs₁)⟩
  have hcont := hψ.toExt.continuous_extRay_angle hs
  obtain ⟨δ, hδ, hδb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hcont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using hθj 0)))
  refine ⟨δ, hδ, _, hs, ?_⟩
  have hbφ : ∀ φ ∈ closedBall θ δ, extRay (psiU c) φ (s₁ / 2) ∈ ball w R := fun φ hφ => hδb hφ
  have key : ∀ j : ℕ, EqOn (fun φ => G^[j] (extRay (psiU c) φ (s₁ / 2)))
      (fun φ => extRay (psiU c) (θ + (φ - θ) / (2 ^ n) ^ j) (s₁ / 2 / (2 ^ n) ^ j)) (closedBall θ δ) := by
    intro j
    induction j with
    | zero => intro φ _; simp
    | succ j ih =>
      refine eqOn_of_iterate_eq (c := c) (convex_closedBall θ δ).isPreconnected n
        ((B.continuousOn_iter _).comp hcont.continuousOn hbφ)
        ((hψ.toExt.continuous_extRay_angle (hsj (j + 1))).comp (by fun_prop)).continuousOn (fun φ hφ => ?_)
        (fun φ _ i _ => iterate_ray_ne_zero hc _ (hsj (j + 1)) i) (mem_closedBall_self hδ.le) ?_
      · have e : (2 : ℝ) ^ n * (θ + (φ - θ) / (2 ^ n) ^ (j + 1)) = θ + (φ - θ) / (2 ^ n) ^ j + m := by
          rw [mul_add, hθ, pow_succ]; field_simp; ring
        have h1 := iterate_ray_div hc e (hsj j)
        rw [div_div, ← pow_succ] at h1
        rw [h1, Function.iterate_succ_apply', B.right _ (B.maps_iter (hbφ φ hφ) j)]
        exact ih hφ
      · have e0 := ih (mem_closedBall_self hδ.le)
        simp only [sub_self, zero_div, add_zero] at e0 ⊢
        have h1 := iterate_ray_div hc hθ (hsj j)
        rw [div_div, ← pow_succ] at h1
        rw [Function.iterate_succ_apply', e0, ← h1]
        exact B.left (hθj (j + 1)) (h1 ▸ hθj j)
  intro φ hφ
  have hφ' : φ ∈ closedBall θ δ := by rwa [mem_closedBall, Real.dist_eq]
  exact (B.tendsto_iter (hbφ φ hφ')).congr fun j => key j hφ'

/-! ## The complement of a side -/

/-- **The complement of a side is connected and unbounded.** -/
theorem compl_sideSet (hc : c ∈ MandelbrotSet) {a b : ℝ} {w : ℂ} (hab : a < b) (hba : b < a + 1) (ha : Lands c a w) (hb : Lands c b w) :
    IsPreconnected (sideSet c a b w)ᶜ ∧ ¬ Bornology.IsBounded (sideSet c a b w)ᶜ := by
  have hψ := isInvBottcher_psiU hc
  have hsub : sideSet c b (a + 1) w ⊆ (sideSet c a b w)ᶜ := fun x h1 h2 => not_side_opposite hc hab hba ha hb h2 h1
  have hray : ∀ φ, b ≤ φ → φ ≤ a + 1 → ∀ s, 0 < s → extRay (psiU c) φ s ∈ closure (sideSet c b (a + 1) w) := by
    intro φ h1 h2 s hs
    have hmaps : MapsTo (fun x => extRay (psiU c) x s) (Ioo b (a + 1)) (sideSet c b (a + 1) w) := fun x hx =>
      hψ.ptSide_extRay (by linarith) (tendsto_extRay_of_dynRay hb) hx.1 hx.2 hs
    refine hmaps.closure (hψ.toExt.continuous_extRay_angle hs) ?_
    rw [closure_Ioo hba.ne]
    exact ⟨h1, h2⟩
  constructor
  · refine (isPreconnected_sideSet hc hba (by linarith) hb ha.add_one).subset_closure hsub fun x hx => ?_
    by_cases hΓ : x ∈ rayGraph (psiU c) a b w
    · rcases hΓ with rfl | ⟨s, hs, rfl | rfl⟩
      · refine isClosed_closure.mem_of_tendsto (tendsto_extRay_of_dynRay hb) ?_
        filter_upwards [self_mem_nhdsWithin] with s hs using hray b le_rfl hba.le s hs
      · rw [← extRay_add_one]; exact hray _ hba.le le_rfl s hs
      · exact hray b le_rfl hba.le s hs
    · exact subset_closure ((side_or_opposite hc hab hba ha hb hΓ).resolve_left hx)
  · intro hB
    obtain ⟨M, hM⟩ := hB.isCompact_closure.bddAbove_image (continuous_green_function c).continuousOn
    have hs : 0 < max M 0 + 1 := by positivity
    have h1 : extRay (psiU c) ((b + (a + 1)) / 2) (max M 0 + 1) ∈ sideSet c b (a + 1) w :=
      hψ.ptSide_extRay (by linarith) (tendsto_extRay_of_dynRay hb) (by linarith) (by linarith) hs
    have h2 := hM (mem_image_of_mem _ (subset_closure (hsub h1)))
    rw [hψ.green_extRay _ hs] at h2
    linarith [le_max_left M 0]

/-! ## The pairs -/

/-- Pairs of rays `(a_k, b_k)`, landing at `z_k`, that tend to the angles `θ`, `θ'` under the pull-back by `n` doublings. -/
structure PairNest (c : ℂ) (n : ℕ) (a b : ℕ → ℝ) (z : ℕ → ℂ) (θ θ' : ℝ) (m m' : ℤ) : Prop where
  hc : c ∈ MandelbrotSet
  hn : 1 ≤ n
  lt_left : a 0 < θ
  le : θ ≤ θ'
  lt_right : θ' < b 0
  len : b 0 < a 0 + 1
  rec_left : ∀ k, (2 : ℝ) ^ n * a (k + 1) = a k + m
  rec_right : ∀ k, (2 : ℝ) ^ n * b (k + 1) = b k + m'
  fix_left : (2 : ℝ) ^ n * θ = θ + m
  fix_right : (2 : ℝ) ^ n * θ' = θ' + m'
  land_left : ∀ k, Lands c (a k) (z k)
  land_right : ∀ k, Lands c (b k) (z k)
  ne : ∀ k, z (k + 1) ≠ z 0

namespace PairNest

variable {n : ℕ} {a b : ℕ → ℝ} {z : ℕ → ℂ} {θ θ' : ℝ} {m m' : ℤ}

/-- The side `(a_k, b_k)`. -/
def inn (c : ℂ) (a b : ℕ → ℝ) (z : ℕ → ℂ) (k : ℕ) : Set ℂ := sideSet c (a k) (b k) (z k)

/-- The side `(b_k, a_k + 1)`. -/
def out (c : ℂ) (a b : ℕ → ℝ) (z : ℕ → ℂ) (k : ℕ) : Set ℂ := sideSet c (b k) (a k + 1) (z k)

/-- The union `A` of the strips between the pair `0` and the pair `k`. -/
def region (c : ℂ) (a b : ℕ → ℝ) (z : ℕ → ℂ) : Set ℂ := inn c a b z 0 ∩ ⋃ k, out c a b z k

lemma two_le (D : PairNest c n a b z θ θ' m m') : (2 : ℝ) ≤ 2 ^ n := by
  simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) D.hn

lemma left_aux (D : PairNest c n a b z θ θ' m m') (k : ℕ) : θ - a k = (θ - a 0) / (2 ^ n) ^ k ∧ 0 < θ - a k := by
  have h2 := D.two_le
  have h0 : 0 < θ - a 0 := sub_pos.2 D.lt_left
  have e : θ - a k = (θ - a 0) / (2 ^ n) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← div_div, ← ih, eq_div_iff (by linarith)]
      linarith [D.rec_left k, D.fix_left]
  exact ⟨e, e ▸ by positivity⟩

lemma right_aux (D : PairNest c n a b z θ θ' m m') (k : ℕ) : b k - θ' = (b 0 - θ') / (2 ^ n) ^ k ∧ 0 < b k - θ' := by
  have h2 := D.two_le
  have h0 : 0 < b 0 - θ' := sub_pos.2 D.lt_right
  have e : b k - θ' = (b 0 - θ') / (2 ^ n) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← div_div, ← ih, eq_div_iff (by linarith)]
      linarith [D.rec_right k, D.fix_right]
  exact ⟨e, e ▸ by positivity⟩

lemma a_strictMono (D : PairNest c n a b z θ θ' m m') : StrictMono a := strictMono_nat_of_lt_succ fun k => by
  nlinarith [D.two_le, D.rec_left k, D.fix_left, (D.left_aux k).2, (D.left_aux (k + 1)).2]

lemma b_strictAnti (D : PairNest c n a b z θ θ' m m') : StrictAnti b := strictAnti_nat_of_succ_lt fun k => by
  nlinarith [D.two_le, D.rec_right k, D.fix_right, (D.right_aux k).2, (D.right_aux (k + 1)).2]

lemma ab (D : PairNest c n a b z θ θ' m m') (j k : ℕ) : a j < b k := by
  linarith [(D.left_aux j).2, (D.right_aux k).2, D.le]

lemma ba (D : PairNest c n a b z θ θ' m m') (j k : ℕ) : b k < a j + 1 := by
  linarith [D.a_strictMono.monotone (Nat.zero_le j), D.b_strictAnti.antitone (Nat.zero_le k), D.len]

lemma tendsto_a (D : PairNest c n a b z θ θ' m m') : Tendsto a atTop (𝓝 θ) := by
  have h : Tendsto (fun k : ℕ => θ - (θ - a 0) / (2 ^ n) ^ k) atTop (𝓝 (θ - 0)) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by linarith [D.two_le])).const_div_atTop _).const_sub θ
  rw [sub_zero] at h
  exact h.congr fun k => by rw [← (D.left_aux k).1]; ring

lemma tendsto_b (D : PairNest c n a b z θ θ' m m') : Tendsto b atTop (𝓝 θ') := by
  have h : Tendsto (fun k : ℕ => θ' + (b 0 - θ') / (2 ^ n) ^ k) atTop (𝓝 (θ' + 0)) :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by linarith [D.two_le])).const_div_atTop _).const_add θ'
  rw [add_zero] at h
  exact h.congr fun k => by rw [← (D.right_aux k).1]; ring

/-! ### The sides -/

lemma isOpen_inn (D : PairNest c n a b z θ θ' m m') (k : ℕ) : IsOpen (inn c a b z k) :=
  isOpen_sideSet D.hc (D.ab k k) (D.ba k k) (D.land_left k) (D.land_right k)

lemma isOpen_out (D : PairNest c n a b z θ θ' m m') (k : ℕ) : IsOpen (out c a b z k) :=
  isOpen_sideSet D.hc (D.ba k k) (by linarith [D.ab k k]) (D.land_right k) (D.land_left k).add_one

lemma isOpen_region (D : PairNest c n a b z θ θ' m m') : IsOpen (region c a b z) :=
  (D.isOpen_inn 0).inter (isOpen_iUnion D.isOpen_out)

lemma not_both (D : PairNest c n a b z θ θ' m m') {k : ℕ} {x : ℂ} (h1 : x ∈ inn c a b z k) (h2 : x ∈ out c a b z k) : False :=
  not_side_opposite D.hc (D.ab k k) (D.ba k k) (D.land_left k) (D.land_right k) h1 h2

lemma cover (D : PairNest c n a b z θ θ' m m') {k : ℕ} {x : ℂ} (h : x ∉ rayGraph (psiU c) (a k) (b k) (z k)) :
    x ∈ inn c a b z k ∨ x ∈ out c a b z k :=
  side_or_opposite D.hc (D.ab k k) (D.ba k k) (D.land_left k) (D.land_right k) h

lemma not_graph_inn {k : ℕ} {x : ℂ} (h : x ∈ inn c a b z k) : x ∉ rayGraph (psiU c) (a k) (b k) (z k) := PtSide.not_mem h

lemma not_graph_out {k : ℕ} {x : ℂ} (h : x ∈ out c a b z k) : x ∉ rayGraph (psiU c) (a k) (b k) (z k) := by
  rintro (e | ⟨s, hs, e | e⟩)
  · exact PtSide.not_mem h (Or.inl e)
  · exact PtSide.not_mem h (Or.inr ⟨s, hs, Or.inr (by rw [extRay_add_one]; exact e)⟩)
  · exact PtSide.not_mem h (Or.inr ⟨s, hs, Or.inl e⟩)

lemma inn_one_subset (D : PairNest c n a b z θ θ' m m') : inn c a b z 1 ⊆ inn c a b z 0 := fun _ hx =>
  PtSide.mono (isInvBottcher_psiU D.hc) D.hc (D.a_strictMono Nat.zero_lt_one) (D.b_strictAnti Nat.zero_lt_one) (D.ba 0 0)
    (tendsto_extRay_of_dynRay (D.land_left 1)) (tendsto_extRay_of_dynRay (D.land_right 1)) (tendsto_extRay_of_dynRay (D.land_right 0)) hx

lemma out_mono (D : PairNest c n a b z θ θ' m m') : Monotone (out c a b z) := monotone_nat_of_le_succ fun k _ hx =>
  PtSide.mono (isInvBottcher_psiU D.hc) D.hc (D.b_strictAnti k.lt_succ_self) (by linarith [D.a_strictMono k.lt_succ_self])
    (by linarith [D.ab (k + 1) (k + 1)]) (tendsto_extRay_of_dynRay (D.land_right k))
    (tendsto_extRay_of_dynRay (D.land_left k).add_one) (tendsto_extRay_of_dynRay (D.land_left (k + 1)).add_one) hx

/-- The strip between the pairs `0` and `k + 1`. -/
lemma isPreconnected_strip (D : PairNest c n a b z θ θ' m m') (k : ℕ) : IsPreconnected (out c a b z (k + 1) ∩ inn c a b z 0) :=
  MLC.Quadratic.isPreconnected_strip D.hc (D.a_strictMono k.succ_pos) (D.ab _ _) (D.b_strictAnti k.succ_pos) (D.ba 0 0)
    (D.land_left _) (D.land_right _) (D.land_left 0) (D.land_right 0) (D.ne k)

lemma strip_subset (k : ℕ) : out c a b z k ∩ inn c a b z 0 ⊆ region c a b z := fun _ h => ⟨h.2, mem_iUnion.2 ⟨k, h.1⟩⟩

/-- The rays between `a_j` and `b_j` are in the side `j`. -/
lemma ray_inn (D : PairNest c n a b z θ θ' m m') {j : ℕ} {φ s : ℝ} (h1 : a j < φ) (h2 : φ < b j) (hs : 0 < s) :
    extRay (psiU c) φ s ∈ inn c a b z j :=
  (isInvBottcher_psiU D.hc).ptSide_extRay (D.ba j j) (tendsto_extRay_of_dynRay (D.land_left j)) h1 h2 hs

lemma ray_out_left (D : PairNest c n a b z θ θ' m m') {k : ℕ} {φ s : ℝ} (h1 : a 0 < φ) (h2 : φ < a k) (hs : 0 < s) :
    extRay (psiU c) φ s ∈ out c a b z k := by
  rw [← extRay_add_one]
  exact (isInvBottcher_psiU D.hc).ptSide_extRay (by linarith [D.ab k k]) (tendsto_extRay_of_dynRay (D.land_right k))
    (by linarith [D.ba 0 k]) (by linarith) hs

lemma ray_out_right (D : PairNest c n a b z θ θ' m m') {k : ℕ} {φ s : ℝ} (h1 : b k < φ) (h2 : φ < b 0) (hs : 0 < s) :
    extRay (psiU c) φ s ∈ out c a b z k :=
  (isInvBottcher_psiU D.hc).ptSide_extRay (by linarith [D.ab k k]) (tendsto_extRay_of_dynRay (D.land_right k))
    h1 (by linarith [D.ba k 0]) hs

lemma ray_left (D : PairNest c n a b z θ θ' m m') {φ s : ℝ} (h1 : a 0 < φ) (h2 : φ < θ) (hs : 0 < s) :
    extRay (psiU c) φ s ∈ region c a b z := by
  obtain ⟨k, hk⟩ := (D.tendsto_a.eventually (lt_mem_nhds h2)).exists
  exact ⟨D.ray_inn h1 (by linarith [D.le, D.lt_right]) hs, mem_iUnion.2 ⟨k, D.ray_out_left h1 hk hs⟩⟩

lemma ray_right (D : PairNest c n a b z θ θ' m m') {φ s : ℝ} (h1 : θ' < φ) (h2 : φ < b 0) (hs : 0 < s) :
    extRay (psiU c) φ s ∈ region c a b z := by
  obtain ⟨k, hk⟩ := (D.tendsto_b.eventually (gt_mem_nhds h1)).exists
  exact ⟨D.ray_inn (by linarith [D.le, D.lt_left]) h2 hs, mem_iUnion.2 ⟨k, D.ray_out_right hk h2 hs⟩⟩

lemma isPreconnected_region (D : PairNest c n a b z θ θ' m m') : IsPreconnected (region c a b z) := by
  have e : region c a b z = ⋃ k, out c a b z (k + 1) ∩ inn c a b z 0 := by
    ext x
    simp only [region, mem_inter_iff, mem_iUnion]
    exact ⟨fun ⟨h, k, hk⟩ => ⟨k, D.out_mono k.le_succ hk, h⟩, fun ⟨k, hk, h⟩ => ⟨h, k + 1, hk⟩⟩
  rw [e]
  have h01 := D.a_strictMono Nat.zero_lt_one
  refine isPreconnected_iUnion ⟨extRay (psiU c) ((a 0 + a 1) / 2) 1, mem_iInter.2 fun k => ?_⟩ D.isPreconnected_strip
  exact ⟨D.out_mono (by omega : 1 ≤ k + 1) (D.ray_out_left (by linarith) (by linarith) one_pos),
    D.ray_inn (by linarith) (by linarith [D.ab 1 0]) one_pos⟩

/-- `f^n` maps the pair `k + 1` to the pair `k`. -/
lemma iterate_z (D : PairNest c n a b z θ θ' m m') (k : ℕ) : (fc c)^[n] (z (k + 1)) = z k := by
  have h1 := (isInvBottcher_psiU D.hc).tendsto_iterate_extRay n (-m) (θ := a (k + 1)) (θ' := a k)
    (by push_cast; linarith [D.rec_left k]) (tendsto_extRay_of_dynRay (D.land_left (k + 1)))
  have h2 : Tendsto (fun s : ℝ => 2 ^ n * s) (𝓝[>] 0) (𝓝[>] 0) := by
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hp hs
  exact tendsto_nhds_unique h1 ((tendsto_extRay_of_dynRay (D.land_left k)).comp h2)

lemma graph_map (D : PairNest c n a b z θ θ' m m') {k : ℕ} {x : ℂ} (hx : x ∈ rayGraph (psiU c) (a (k + 1)) (b (k + 1)) (z (k + 1))) :
    (fc c)^[n] x ∈ rayGraph (psiU c) (a k) (b k) (z k) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rcases hx with rfl | ⟨s, hs, rfl | rfl⟩
  · exact Or.inl (D.iterate_z k)
  · exact Or.inr ⟨2 ^ n * s, mul_pos h2 hs, Or.inl
      ((isInvBottcher_psiU D.hc).iterate_extRay _ hs n _ (-m) (by push_cast; linarith [D.rec_left k]))⟩
  · exact Or.inr ⟨2 ^ n * s, mul_pos h2 hs, Or.inr
      ((isInvBottcher_psiU D.hc).iterate_extRay _ hs n _ (-m') (by push_cast; linarith [D.rec_right k]))⟩

/-! ### The branch -/

/-- **The inverse branch `g` of `f^n` on `A`**: it maps `A` into itself, and the rays near `θ` and near `θ'` to each other. -/
theorem exists_branch (D : PairNest c n a b z θ θ' m m') (hcrit : ∀ j < n, (fc c)^[j] c ∉ region c a b z) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (region c a b z) ∧ MapsTo g (region c a b z) (region c a b z) ∧
      (∀ x ∈ region c a b z, (fc c)^[n] (g x) = x) ∧
      (∀ φ s, a 0 < φ → φ < θ → 0 < s → g (extRay (psiU c) φ s) = extRay (psiU c) ((φ + m) / 2 ^ n) (s / 2 ^ n)) ∧
      ∀ φ s, θ' < φ → φ < b 0 → 0 < s → g (extRay (psiU c) φ s) = extRay (psiU c) ((φ + m') / 2 ^ n) (s / 2 ^ n) := by
  have hψ := isInvBottcher_psiU D.hc
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have h01 := D.a_strictMono Nat.zero_lt_one
  have hr0 := D.rec_left 0
  have hr1 := D.rec_left 1
  set A := region c a b z with hA
  -- the base point
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀, φ₀ = (a 0 + a 1) / 2 := ⟨_, rfl⟩
  have hφ₀1 : a 0 < φ₀ := by linarith
  have hφ₀2 : φ₀ < a 1 := by linarith
  have hφ₀θ : φ₀ < θ := by linarith [(D.left_aux 1).2]
  have hx₀ : extRay (psiU c) φ₀ 1 ∈ A := D.ray_left hφ₀1 hφ₀θ one_pos
  have hdiv : ∀ (φ : ℝ) (l : ℤ), (2 : ℝ) ^ n * ((φ + l) / 2 ^ n) = φ + l := fun φ l => mul_div_cancel₀ _ hp.ne'
  obtain ⟨g, hgd, hg, hg₀⟩ := exists_inverse_branch D.isOpen_region ⟨⟨_, hx₀⟩, D.isPreconnected_region⟩ hx₀ n
    (fun j hj κ hκ => by
      by_cases h0 : (fc c)^[j] c ∈ inn c a b z 0
      · obtain ⟨k, hk⟩ := (isCompact_range κ.continuous).elim_directed_cover (out c a b z) D.isOpen_out
          (by rintro _ ⟨t, rfl⟩; exact (hκ t).2) D.out_mono.directed_le
        obtain ⟨h1, h2⟩ := compl_sideSet D.hc (D.ba k k) (by linarith [D.ab k k]) (D.land_right k) (D.land_left k).add_one
        exact ⟨_, h1, h2, fun h => hcrit j hj ⟨h0, mem_iUnion.2 ⟨k, h⟩⟩, fun t h => h (hk ⟨t, rfl⟩)⟩
      · obtain ⟨h1, h2⟩ := compl_sideSet D.hc (D.ab 0 0) (D.ba 0 0) (D.land_left 0) (D.land_right 0)
        exact ⟨_, h1, h2, h0, fun t h => h (hκ t).1⟩)
    _ (iterate_ray_div D.hc (hdiv φ₀ m) one_pos)
  have hy1 : a 1 < (φ₀ + m) / 2 ^ n := by rw [lt_div_iff₀ hp]; linarith
  have hy2 : (φ₀ + m) / 2 ^ n < a 2 := by rw [div_lt_iff₀ hp]; linarith
  have h1p : (0 : ℝ) < 1 / 2 ^ n := by positivity
  have hgc := hgd.continuousOn
  -- `g(A)` is in the side `1`
  have hin : MapsTo g A (inn c a b z 1) := by
    have hsub : g '' A ⊆ inn c a b z 1 := by
      refine (D.isPreconnected_region.image g hgc).subset_left_of_subset_union (D.isOpen_inn 1) (D.isOpen_out 1)
        (disjoint_left.2 fun x h1 h2 => D.not_both h1 h2) ?_
        ⟨_, mem_image_of_mem g hx₀, hg₀ ▸ D.ray_inn hy1 (by linarith [D.ab 2 1]) h1p⟩
      rintro _ ⟨x, hx, rfl⟩
      exact D.cover fun h => not_graph_inn hx.1 (hg x hx ▸ D.graph_map h)
    exact fun x hx => hsub (mem_image_of_mem g hx)
  -- `g` of the strip `(0, k + 1)` is outside the side `k + 2`
  have hout : ∀ k, MapsTo g (out c a b z (k + 1) ∩ inn c a b z 0) (out c a b z (k + 2)) := by
    intro k
    have hsub : g '' (out c a b z (k + 1) ∩ inn c a b z 0) ⊆ out c a b z (k + 2) := by
      refine ((D.isPreconnected_strip k).image g (hgc.mono (strip_subset _))).subset_left_of_subset_union (D.isOpen_out _)
        (D.isOpen_inn (k + 2)) (disjoint_left.2 fun x h1 h2 => D.not_both h2 h1) ?_
        ⟨_, mem_image_of_mem g ⟨D.out_mono (by omega : 1 ≤ k + 1) (D.ray_out_left hφ₀1 hφ₀2 one_pos),
          D.ray_inn hφ₀1 (by linarith [D.ab 1 0]) one_pos⟩,
          hg₀ ▸ D.out_mono (by omega : 2 ≤ k + 2) (D.ray_out_left (by linarith) hy2 h1p)⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (D.cover fun h => not_graph_out hx.1 (hg x (strip_subset _ hx) ▸ D.graph_map h)).symm
    exact fun x hx => hsub (mem_image_of_mem g hx)
  have hmaps : MapsTo g A A := by
    rintro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hx.2
    exact ⟨D.inn_one_subset (hin hx), mem_iUnion.2 ⟨k + 2, hout k ⟨D.out_mono k.le_succ hk, hx.1⟩⟩⟩
  -- the rays of an interval of angles
  have hrays : ∀ (α β : ℝ) (l : ℤ), (∀ φ s, α < φ → φ < β → 0 < s → extRay (psiU c) φ s ∈ A) →
      (∃ φ s, α < φ ∧ φ < β ∧ 0 < s ∧ g (extRay (psiU c) φ s) = extRay (psiU c) ((φ + l) / 2 ^ n) (s / 2 ^ n)) →
      ∀ φ s, α < φ → φ < β → 0 < s → g (extRay (psiU c) φ s) = extRay (psiU c) ((φ + l) / 2 ^ n) (s / 2 ^ n) := by
    rintro α β l hmem ⟨φ₁, s₁, h1, h2, h3, h4⟩ φ s h1' h2' h3'
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => extRay (psiU c) p.1 p.2) (Ioo α β ×ˢ Ioi 0) :=
      hψ.toExt.continuousOn_extRay2.mono fun p hp => hp.2
    have hc2 : ContinuousOn (fun p : ℝ × ℝ => extRay (psiU c) ((p.1 + l) / 2 ^ n) (p.2 / 2 ^ n)) (Ioo α β ×ˢ Ioi 0) :=
      hψ.toExt.continuousOn_extRay2.comp (f := fun p : ℝ × ℝ => ((p.1 + l) / 2 ^ n, p.2 / 2 ^ n)) (by fun_prop)
        fun p hq => div_pos (show 0 < p.2 from hq.2) hp
    exact eqOn_of_iterate_eq (c := c) ((convex_Ioo α β).prod (convex_Ioi 0)).isPreconnected n
      (u := fun p : ℝ × ℝ => g (extRay (psiU c) p.1 p.2)) (hgc.comp hc1 fun p hp => hmem _ _ hp.1.1 hp.1.2 hp.2) hc2
      (fun p hp => by
        show (fc c)^[n] (g _) = _
        rw [hg _ (hmem _ _ hp.1.1 hp.1.2 hp.2), iterate_ray_div D.hc (hdiv p.1 l) hp.2])
      (fun p hq j _ => iterate_ray_ne_zero D.hc _ (div_pos (show 0 < p.2 from hq.2) hp) j)
      (y := (φ₁, s₁)) ⟨⟨h1, h2⟩, h3⟩ h4 (x := (φ, s)) ⟨⟨h1', h2'⟩, h3'⟩
  have hleft := hrays (a 0) θ m (fun φ s => D.ray_left) ⟨φ₀, 1, hφ₀1, hφ₀θ, one_pos, hg₀⟩
  refine ⟨g, hgd, hmaps, hg, hleft, hrays θ' (b 0) m' (fun φ s => D.ray_right) ?_⟩
  -- `g` maps `z_1` to `z_2`
  have hz1A : z 1 ∈ A := by
    have h12 := D.a_strictMono (show 1 < 2 by norm_num)
    have h21 := D.b_strictAnti (show 1 < 2 by norm_num)
    refine ⟨hψ.ptSide_of_landing (D.ba 0 0) (tendsto_extRay_of_dynRay (D.land_left 0)) h01 (D.ab 1 0)
      (tendsto_extRay_of_dynRay (D.land_left 1)) (D.ne 0), mem_iUnion.2 ⟨2, ?_⟩⟩
    refine hψ.ptSide_of_landing (by linarith [D.ab 2 2]) (tendsto_extRay_of_dynRay (D.land_right 2)) h21 (D.ba 2 1)
      (tendsto_extRay_of_dynRay (D.land_right 1)) fun e => D.ne 0 ?_
    exact (D.iterate_z 1).symm.trans ((congrArg _ e.symm).trans (D.iterate_z 0))
  have hgz : ContinuousAt g (z 1) := hgc.continuousAt (D.isOpen_region.mem_nhds hz1A)
  have hshrink : Tendsto (fun s : ℝ => s / 2 ^ n) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.div_const _).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using div_pos hs hp
  have hz12 : g (z 1) = z 2 := by
    refine tendsto_nhds_unique (hgz.tendsto.comp (tendsto_extRay_of_dynRay (D.land_left 1)))
      (((tendsto_extRay_of_dynRay (D.land_left 2)).comp hshrink).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    show extRay (psiU c) (a 2) (s / 2 ^ n) = g (extRay (psiU c) (a 1) s)
    rw [hleft _ _ h01 (by linarith [(D.left_aux 1).2]) hs, ← hr1, mul_div_cancel_left₀ _ hp.ne']
  -- `f^n` is injective near `z_2`
  have hd2 : deriv ((fc c)^[n]) (z 2) ≠ 0 := by
    intro h0
    have h1 : HasDerivAt g (deriv g (z 1)) (z 1) := (hgd.differentiableAt (D.isOpen_region.mem_nhds hz1A)).hasDerivAt
    have h2 : HasDerivAt ((fc c)^[n]) (deriv ((fc c)^[n]) (z 2)) (g (z 1)) := by
      rw [hz12]; exact (differentiable_iterate_fc c n (z 2)).hasDerivAt
    have h3 := h2.comp (z 1) h1
    have h4 : (fc c)^[n] ∘ g =ᶠ[𝓝 (z 1)] id := by
      filter_upwards [D.isOpen_region.mem_nhds hz1A] with x hx using hg x hx
    have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_id (z 1))
    rw [h0, zero_mul] at h5
    exact zero_ne_one h5
  obtain ⟨μ, hμ, ρ, hρ, δ, hδ, -, -, hexp, -⟩ := iterate_local_inverse hd2
  have hexp := hexp c (by simpa using hδ)
  have e1 := (hgz.tendsto.comp (tendsto_extRay_of_dynRay (D.land_right 1))).eventually
    (closedBall_mem_nhds (g (z 1)) hρ)
  have e2 := ((tendsto_extRay_of_dynRay (D.land_right 2)).comp hshrink).eventually (closedBall_mem_nhds (z 2) hρ)
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
  have hb1 := D.b_strictAnti Nat.zero_lt_one
  have hb1' : θ' < b 1 := by linarith [(D.right_aux 1).2]
  have eb : (b 1 + m') / 2 ^ n = b 2 := by rw [← D.rec_right 1, mul_div_cancel_left₀ _ hp.ne']
  refine ⟨b 1, s, hb1', hb1, hs, ?_⟩
  rw [eb]
  rw [hz12, dist_eq_norm] at hs1
  rw [dist_eq_norm] at hs2
  refine iterate_local_inverse_unique hμ hexp hs1 hs2 ?_
  show (fc c)^[n] (g _) = (fc c)^[n] (extRay (psiU c) (b 2) (s / 2 ^ n))
  rw [hg _ (D.ray_right hb1' hb1 hs), iterate_ray_div D.hc (D.rec_right 1) hs]

/-- **Two periodic rays that are limits of pairs of rays land together.** -/
theorem limits_land_together (D : PairNest c n a b z θ θ' m m') (hcrit : ∀ j < n, (fc c)^[j] c ∉ region c a b z) {w w' : ℂ}
    (hw : Lands c θ w) (hw' : Lands c θ' w') (hrep : 1 < ‖deriv ((fc c)^[n]) w‖) (hrep' : 1 < ‖deriv ((fc c)^[n]) w'‖) : w = w' := by
  have hψ := isInvBottcher_psiU D.hc
  have h2 := D.two_le
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨g, hgd, hmaps, hg, hl, hr⟩ := D.exists_branch hcrit
  -- the iterates of `g` on the rays
  have hiter : ∀ (ϑ : ℝ) (l : ℤ), (2 : ℝ) ^ n * ϑ = ϑ + l →
      ∀ φ s, 0 < s → (∀ j : ℕ, ∀ s, 0 < s → g (extRay (psiU c) (ϑ + (φ - ϑ) / (2 ^ n) ^ j) s) =
        extRay (psiU c) ((ϑ + (φ - ϑ) / (2 ^ n) ^ j + l) / 2 ^ n) (s / 2 ^ n)) →
      ∀ j : ℕ, g^[j] (extRay (psiU c) φ s) = extRay (psiU c) (ϑ + (φ - ϑ) / (2 ^ n) ^ j) (s / (2 ^ n) ^ j) := by
    intro ϑ l hϑ φ s hs hstep j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, hstep j _ (by positivity), div_div, ← pow_succ]
      congr 1
      rw [div_eq_iff hp.ne', pow_succ]
      field_simp
      linear_combination (-(2 ^ n) ^ j : ℝ) * hϑ
  have hdiv : ∀ x : ℝ, 0 < x → ∀ j : ℕ, 0 < x / (2 ^ n) ^ j ∧ x / (2 ^ n) ^ j ≤ x := fun x hx j =>
    ⟨by positivity, div_le_self hx.le (one_le_pow₀ (by linarith))⟩
  obtain ⟨δ, hδ, s, hs, hlim⟩ := exists_tendsto_rays D.hc D.fix_left hw hrep
  obtain ⟨δ', hδ', s', hs', hlim'⟩ := exists_tendsto_rays D.hc D.fix_right hw' hrep'
  obtain ⟨ε, hε, hεδ, hεa⟩ : ∃ ε > 0, ε ≤ δ ∧ ε < θ - a 0 :=
    ⟨min δ ((θ - a 0) / 2), lt_min hδ (by linarith [D.lt_left]), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith [D.lt_left])⟩
  obtain ⟨ε', hε', hεδ', hεb⟩ : ∃ ε > 0, ε ≤ δ' ∧ ε < b 0 - θ' :=
    ⟨min δ' ((b 0 - θ') / 2), lt_min hδ' (by linarith [D.lt_right]), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith [D.lt_right])⟩
  have l1 := hlim (θ - ε) (by rw [show θ - ε - θ = -ε by ring, abs_neg, abs_of_pos hε]; exact hεδ)
  have l2 := hlim' (θ' + ε') (by rw [show θ' + ε' - θ' = ε' by ring, abs_of_pos hε']; exact hεδ')
  have i1 := hiter θ m D.fix_left (θ - ε) s hs fun j s hs => by
    have h := hdiv ε hε j
    have e : (θ - ε - θ) / (2 ^ n) ^ j = -(ε / (2 ^ n) ^ j) := by rw [show θ - ε - θ = -ε by ring, neg_div]
    exact hl _ _ (by rw [e]; linarith) (by rw [e]; linarith) hs
  have i2 := hiter θ' m' D.fix_right (θ' + ε') s' hs' fun j s hs => by
    have h := hdiv ε' hε' j
    rw [show θ' + ε' - θ' = ε' by ring]
    exact hr _ _ (by linarith) (by linarith) hs
  refine no_two_limits D.isOpen_region D.isPreconnected_region hgd hmaps ?_ (D.ray_left (φ := θ - ε) (by linarith) (by linarith) hs)
    (D.ray_right (φ := θ' + ε') (by linarith) (by linarith) hs') ?_ (l1.congr fun j => (i1 j).symm) (l2.congr fun j => (i2 j).symm)
  · -- the potential does not grow
    intro K hK hKc
    obtain ⟨M, hM⟩ := hKc.bddAbove_image (continuous_green_function c).continuousOn
    refine ⟨_, fun j x hx => norm_le_of_green_le c (B := M) ?_⟩
    have hgr : ∀ j : ℕ, green_function c (g^[j] x) ≤ green_function c x := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        have h1 := green_iterate c n (g (g^[j] x))
        rw [hg _ (hmaps.iterate j (hK hx))] at h1
        rw [Function.iterate_succ_apply']
        have h3 := green_function_nonneg c (g (g^[j] x))
        nlinarith
    exact (hgr j).trans (hM (mem_image_of_mem _ hx))
  · -- `w` is in the closure of all the sides
    rintro ⟨-, hwo⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hwo
    obtain ⟨t, ht1, ht⟩ := (((tendsto_extRay_of_dynRay hw).eventually ((D.isOpen_out k).mem_nhds hk)).and self_mem_nhdsWithin).exists
    exact D.not_both (D.ray_inn (by linarith [(D.left_aux k).2]) (by linarith [(D.right_aux k).2, D.le]) ht) ht1

end PairNest

end

end MLC.Quadratic
