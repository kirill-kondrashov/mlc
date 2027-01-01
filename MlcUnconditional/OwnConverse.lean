import MlcUnconditional.OwnCopies
import MlcUnconditional.Doubling
import Mlc.Foundations.FCaraMandelbrot

/-!
# MLC implies the necklace statement by rays

The converse of `locallyConnectedSpace_of_rayNecklace`, also **with nothing of the external project**. So the necklace statement for the copies that are defined by rays is equivalent to MLC (`rayNecklace_iff_locallyConnected`).

Let `K` be a copy of period `q ≥ 2` of `c`, and let `M` be locally connected, with the landing map `L` of the parameter rays.

1. `IsExtCoord.not_linked`: the angles of two disjoint pieces of one depth are not linked.
2. `RayCopy.cycle`: so the angles of the pieces on the critical orbit form a `Doubling.Cycle`, and the angles of a deep piece at the critical value are within `2^{-(q-1)}` of one of two angles (`RayCopy.exists_two_centers`).
   With `ray_mem_famPiece` the same holds for the angles of a deep parameter piece `P`.
3. `RayCopy.frontier_subset`: `∂K ⊆ ∂M`. A component of the interior of `M` that meets `K` is in `K`, because `∂P ∩ M` is finite.
4. So `∂K` is, up to a finite set, in two discs of radius `ε`, where `ε` is the oscillation of `L` at the scale `2^{-(q-1)}`. As `K` is connected, its diameter is at most `4 ε` (`diam_le_of_frontier`).

The external project proves the converse for its copies by the two rays at the root of a copy. Here no root is used, and the two angles come from the doubling alone.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-! ## Pieces and angles -/

section Plane

variable {G : ℂ → ℝ} {ψ : ℂ → ℂ}

/-- The exterior coordinate above the potential `L`, scaled. -/
theorem IsExtCoord.above (h : IsExtCoord G ψ) {L : ℝ} (hL : 0 ≤ L) :
    IsExtCoord (fun z => G ((Real.exp L : ℂ) * z) - L) (fun w => ψ ((Real.exp L : ℂ) * w) / (Real.exp L : ℂ)) := by
  have he : (Real.exp L : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos L).ne'
  have hn : ∀ w : ℂ, ‖(Real.exp L : ℂ) * w‖ = Real.exp L * ‖w‖ := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos L)]
  have h1 : ∀ w : ℂ, 1 < ‖w‖ → 1 < ‖(Real.exp L : ℂ) * w‖ := fun w hw => by
    rw [hn]; nlinarith [Real.one_le_exp hL]
  refine ⟨(h.cont.comp (continuous_const.mul continuous_id)).sub continuous_const, ?_, fun w hw => ?_, fun w hw w' hw' e => ?_, fun ε hε => ?_⟩
  · exact (h.diff.comp (differentiable_id.const_mul _).differentiableOn fun w hw => h1 w hw).div_const _
  · show G (_ * (_ / _)) - L = _
    rw [mul_div_cancel₀ _ he, h.green _ (h1 w hw), hn, Real.log_mul (Real.exp_pos L).ne' (by linarith), Real.log_exp]; ring
  · exact mul_left_cancel₀ he (h.inj (h1 w hw) (h1 w' hw') ((div_left_inj₀ he).1 e))
  · obtain ⟨R', hR'⟩ := h.asymp ε hε
    refine ⟨R' / Real.exp L, fun w hw => ?_⟩
    rw [div_div]
    exact hR' _ (by rw [hn]; rwa [div_lt_iff₀' (Real.exp_pos L)] at hw)

lemma extRay_above (L θ s : ℝ) : extRay (fun w => ψ ((Real.exp L : ℂ) * w) / (Real.exp L : ℂ)) θ s = extRay ψ θ (s + L) / (Real.exp L : ℂ) := by
  have e : (Real.exp L : ℂ) * Complex.exp (((2 * π * θ : ℝ) : ℂ) * I + (s : ℂ)) = Complex.exp (((2 * π * θ : ℝ) : ℂ) * I + ((s + L : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  unfold extRay
  simp only [e]

/-- **Disjoint connected sets below a potential are not linked.** `P` and `Q` are open, connected, disjoint, below the potential `L`, and contain the rays `x`, `y` and `u`, `v` below `L`. -/
theorem IsExtCoord.not_linked (h : IsExtCoord G ψ) {L : ℝ} (hL : 0 < L) {P Q : Set ℂ} (hP : IsOpen P) (hPc : IsPreconnected P) (hQ : IsOpen Q) (hQc : IsPreconnected Q)
    (hPQ : Disjoint P Q) (hPL : ∀ z ∈ P, G z < L) (hQL : ∀ z ∈ Q, G z < L) {x y u v : ℝ} (hx : ∀ s, 0 < s → s < L → extRay ψ x s ∈ P) (hy : ∀ s, 0 < s → s < L → extRay ψ y s ∈ P)
    (hu : ∀ s, 0 < s → s < L → extRay ψ u s ∈ Q) (hv : ∀ s, 0 < s → s < L → extRay ψ v s ∈ Q) (h1 : x < u) (h2 : u < y) (h3 : y < v) (h4 : v < x + 1) : False := by
  set e : ℂ := (Real.exp L : ℂ) with hedef
  have he : e ≠ 0 := by rw [hedef]; exact_mod_cast (Real.exp_pos L).ne'
  have hL2 : 0 < L / 2 := half_pos hL
  have hL3 : L / 2 ≤ L + 1 := by linarith
  have hang : ∀ {a b : ℝ}, 0 < b - a → b - a < 1 → ∀ k : ℤ, a ≠ b + k := fun {a b} e1 e2 k hk => by
    have f1 : (-1 : ℝ) < k := by linarith
    have f2 : (k : ℝ) < 0 := by linarith
    have g1 : -1 < k := by exact_mod_cast f1
    have g2 : k < 0 := by exact_mod_cast f2
    omega
  have hang' : ∀ {a b : ℝ}, 0 < b - a → b - a < 1 → ∀ k : ℤ, b ≠ a + k := fun {a b} e1 e2 k hk => hang e1 e2 (-k) (by push_cast; linarith)
  -- the part of a ray up to `L + 1`
  have seg : ∀ θ, JoinedIn (extRay ψ θ '' Icc (L / 2) (L + 1)) (extRay ψ θ (L / 2)) (extRay ψ θ (L + 1)) := fun θ =>
    ⟨h.raySeg θ hL2 hL3, fun t => ⟨_, ⟨by have := mul_nonneg t.2.1 (by linarith : (0 : ℝ) ≤ L + 1 - L / 2); linarith,
      by nlinarith [mul_le_mul_of_nonneg_right t.2.2 (by linarith : (0 : ℝ) ≤ L + 1 - L / 2)]⟩, (h.raySeg_apply θ hL2 hL3 t).symm⟩⟩
  have jP : JoinedIn P (extRay ψ x (L / 2)) (extRay ψ y (L / 2)) :=
    (hP.isConnected_iff_isPathConnected.1 ⟨⟨_, hx _ hL2 (by linarith)⟩, hPc⟩).joinedIn _ (hx _ hL2 (by linarith)) _ (hy _ hL2 (by linarith))
  have jQ : JoinedIn Q (extRay ψ u (L / 2)) (extRay ψ v (L / 2)) :=
    (hQ.isConnected_iff_isPathConnected.1 ⟨⟨_, hu _ hL2 (by linarith)⟩, hQc⟩).joinedIn _ (hu _ hL2 (by linarith)) _ (hv _ hL2 (by linarith))
  obtain ⟨g1, hg1⟩ := seg x
  obtain ⟨g2, hg2⟩ := (jP.mono subset_union_left).trans ((seg y).mono (subset_union_right (s := P)))
  obtain ⟨p, hp⟩ := (((seg u).symm.mono (subset_union_right (s := Q))).mono (subset_union_left (t := extRay ψ v '' Icc (L / 2) (L + 1)))).trans
    ((jQ.mono (subset_union_left.trans subset_union_left)).trans ((seg v).mono subset_union_right))
  -- the path `p` avoids the rays `x`, `y` and the set `P`
  have aray : ∀ {θ : ℝ}, (∀ s, 0 < s → s < L → extRay ψ θ s ∈ P) → (∀ k : ℤ, u ≠ θ + k) → (∀ k : ℤ, v ≠ θ + k) → ∀ t s, 0 < s → p t ≠ extRay ψ θ s := fun {θ} hθ hθu hθv t s hs hE => by
    rcases hp t with (hq | ⟨s', hs', hq⟩) | ⟨s', hs', hq⟩
    · rcases lt_or_ge s L with hsL | hsL
      · exact disjoint_left.1 hPQ (hθ s hs hsL) (hE ▸ hq)
      · have := hQL _ hq; rw [hE, h.green_extRay θ hs] at this; linarith
    · exact h.extRay_ne_of_angle (hL2.trans_le hs'.1) hs hθu (hq.trans hE)
    · exact h.extRay_ne_of_angle (hL2.trans_le hs'.1) hs hθv (hq.trans hE)
  have ax := aray hx (hang' (by linarith) (by linarith)) (hang' (by linarith) (by linarith))
  have ay := aray hy (hang (by linarith) (by linarith)) (hang' (by linarith) (by linarith))
  have aP : ∀ t, p t ∉ P := fun t hP' => by
    rcases hp t with (hq | ⟨s', hs', hq⟩) | ⟨s', hs', hq⟩
    · exact disjoint_left.1 hPQ hP' hq
    · rcases lt_or_ge s' L with hsL | hsL
      · exact disjoint_left.1 hPQ hP' (hq ▸ hu s' (hL2.trans_le hs'.1) hsL)
      · have := hPL _ hP'; rw [← hq, h.green_extRay u (hL2.trans_le hs'.1)] at this; linarith
    · rcases lt_or_ge s' L with hsL | hsL
      · exact disjoint_left.1 hPQ hP' (hq ▸ hv s' (hL2.trans_le hs'.1) hsL)
      · have := hPL _ hP'; rw [← hq, h.green_extRay v (hL2.trans_le hs'.1)] at this; linarith
  have hE := h.above hL.le
  have r1 : ∀ θ, extRay (fun w => ψ ((Real.exp L : ℂ) * w) / (Real.exp L : ℂ)) θ 1 = extRay ψ θ (L + 1) / e := fun θ => by rw [extRay_above, add_comm]
  have cdiv : Continuous fun z : ℂ => z / e := continuous_id.div_const _
  have low : ∀ {θ s : ℝ}, 0 < s → OnRayOrLow (fun z => G ((Real.exp L : ℂ) * z) - L) (fun w => ψ ((Real.exp L : ℂ) * w) / (Real.exp L : ℂ)) θ (extRay ψ θ s / e) := fun {θ s} hs => by
    rcases le_or_gt s L with hsL | hsL
    · refine .inl ?_
      show G (e * (_ / e)) - L ≤ 0
      rw [mul_div_cancel₀ _ he, h.green_extRay θ hs]; linarith
    · exact .inr ⟨s - L, by linarith, by rw [extRay_above]; congr 2; ring⟩
  have hdiv : ∀ {a b : ℂ}, a / e = b / e → a = b := fun {a b} hab => (div_left_inj₀ he).1 hab
  refine hE.curves_separate (θ₁ := x) (θ₂ := y) (φ₁ := u) (φ₂ := v) (s₁ := 1) (s₂ := 1) (by linarith) (by linarith) (ρ₀ := 1) one_pos
    ((g1.map cdiv).cast rfl (r1 x)) ((g2.map cdiv).cast rfl (r1 y)) (fun t => ?_) (fun t => ?_) ⟨h1, h2⟩ ⟨h3, h4⟩ one_pos one_pos
    ⟨fun t => p t / e, p.continuous.div_const _⟩ ?_ ?_ (fun t s hts => ?_) (fun t s hts => ?_) (fun t s hs hts => ?_) (fun t s hs hts => ?_)
  · show OnRayOrLow _ _ x (g1 t / e)
    obtain ⟨s, hs, hq⟩ := hg1 t
    rw [← hq]; exact low (hL2.trans_le hs.1)
  · show OnRayOrLow _ _ y (g2 t / e)
    rcases hg2 t with hq | ⟨s, hs, hq⟩
    · refine .inl ?_
      show G (e * (_ / e)) - L ≤ 0
      rw [mul_div_cancel₀ _ he]; linarith [hPL _ hq]
    · rw [← hq]; exact low (hL2.trans_le hs.1)
  · show p 0 / e = _
    rw [r1, p.source]
  · show p 1 / e = _
    rw [r1, p.target]
  · have hts : p t = g1 s := hdiv hts
    obtain ⟨s', hs', hq⟩ := hg1 s
    exact ax t s' (hL2.trans_le hs'.1) (hts.trans hq.symm)
  · have hts : p t = g2 s := hdiv hts
    rcases hg2 s with hq | ⟨s', hs', hq⟩
    · exact aP t (hts ▸ hq)
    · exact ay t s' (hL2.trans_le hs'.1) (hts.trans hq.symm)
  · rw [extRay_above] at hts
    exact ax t (s + L) (by linarith) (hdiv hts)
  · rw [extRay_above] at hts
    exact ay t (s + L) (by linarith) (hdiv hts)
end Plane

/-! ## The angles of the pieces -/

namespace RayCopy

variable {c : ℂ} {q : ℕ}

/-- The puzzle of the copy at `c`. -/
def base (C : RayCopy c q) : PuzzleBase c := C.fam.toGraphFamily.base C.mem C.pos

/-- The angles of the piece of depth `n` at `z`. -/
def angles (C : RayCopy c q) (n : ℕ) (z : ℂ) : Set ℝ := {φ | ∃ s, 1 < s ∧ dynRay c φ s ∈ C.base.piece n z}

lemma orbit_mem (C : RayCopy c q) (n j : ℕ) : (fc c)^[j + 1] 0 ∈ C.base.domain n := by
  rw [Function.iterate_succ_apply, fc_zero_eq]
  exact critF_mem_famDom.2 (C.dom _)

lemma zero_mem (C : RayCopy c q) (n : ℕ) : (0 : ℂ) ∈ C.base.domain (n + 1) := by
  rw [PuzzleBase.domain_succ, mem_preimage]; exact C.orbit_mem n 0

lemma ray_mem (C : RayCopy c q) (hc : c ∈ MandelbrotSet) {n : ℕ} {z : ℂ} {φ : ℝ} (h : φ ∈ C.angles n z) {s : ℝ} (hs : 1 < s) (hs' : s < Real.exp (C.ρ / 2 ^ n)) :
    dynRay c φ s ∈ C.base.piece n z := by
  obtain ⟨t, ht, hm⟩ := h
  obtain ⟨h1, h2⟩ := (C.fam.toGraphFamily.dynRay_mem_iff C.mem (eG_lt_of_one_lt hc ht)).1 (C.base.piece_subset_domain n z hm)
  rw [← C.base.piece_eq_of_mem hm]
  exact C.fam.ray_piece C.mem h2 (eG_lt_of_one_lt hc ht) (eG_lt_of_one_lt hc hs) h1 hs'

lemma angles_mono (C : RayCopy c q) {m n : ℕ} (hmn : m ≤ n) {z : ℂ} (hz : z ∈ C.base.domain n) : C.angles n z ⊆ C.angles m z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rintro φ ⟨s, hs, h⟩
  exact ⟨s, hs, C.base.piece_mono hz h⟩

lemma angles_add_int (C : RayCopy c q) {n : ℕ} {z : ℂ} {φ : ℝ} (h : φ ∈ C.angles n z) (k : ℤ) : φ + k ∈ C.angles n z := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, by rwa [dynRay_add_int c φ k (by linarith)]⟩

lemma two_mul_mem_angles (C : RayCopy c q) (hc : c ∈ MandelbrotSet) {n : ℕ} {z : ℂ} {φ : ℝ} (h : φ ∈ C.angles (n + 1) z) : 2 * φ ∈ C.angles n (fc c z) := by
  obtain ⟨s, hs, h⟩ := h
  have hz : z ∈ C.base.domain (n + 1) := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
  refine ⟨s ^ 2, by nlinarith, ?_⟩
  rw [← fc_dynRay (eG_lt_of_one_lt hc hs), ← C.base.image_piece_succ hz]
  exact mem_image_of_mem _ h

/-- **The angles of two different pieces of one depth are not linked.** -/
lemma angles_not_linked (C : RayCopy c q) (hc : c ∈ MandelbrotSet) {n : ℕ} {z w : ℂ} (hzw : Disjoint (C.base.piece n z) (C.base.piece n w)) {x y u v : ℝ}
    (hx : x ∈ C.angles n z) (hy : y ∈ C.angles n z) (hu : u ∈ C.angles n w) (hv : v ∈ C.angles n w) (h1 : x < u) (h2 : u < y) (h3 : y < v) (h4 : v < x + 1) : False := by
  have hL : 0 < C.ρ / 2 ^ n := div_pos C.pos (by positivity)
  have key : ∀ {θ : ℝ} {z : ℂ}, θ ∈ C.angles n z → ∀ s, 0 < s → s < C.ρ / 2 ^ n → extRay (psiU c) θ s ∈ C.base.piece n z := fun {θ z} hθ s hs hs' => by
    rw [extRay_eq_dynRay]
    exact C.ray_mem hc hθ (Real.one_lt_exp_iff.2 hs) (Real.exp_lt_exp.2 hs')
  exact (isInvBottcher_psiU hc).toExt.not_linked hL (C.base.isOpen_piece n z) isPreconnected_connectedComponentIn (C.base.isOpen_piece n w) isPreconnected_connectedComponentIn hzw
    (fun p hp => C.base.green_lt_of_mem_domain (C.base.piece_subset_domain n z hp)) (fun p hp => C.base.green_lt_of_mem_domain (C.base.piece_subset_domain n w hp))
    (key hx) (key hy) (key hu) (key hv) h1 h2 h3 h4

/-- The image of a piece under `k` steps is in a piece. -/
lemma iterate_mem_piece (C : RayCopy c q) {n : ℕ} : ∀ (k : ℕ) {z w : ℂ}, w ∈ C.base.piece (n + k) z → (fc c)^[k] w ∈ C.base.piece n ((fc c)^[k] z) := by
  intro k
  induction k with
  | zero => exact fun h => h
  | succ k ih =>
    intro z w h
    have hz : z ∈ C.base.domain (n + k + 1) := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (by rw [← C.base.image_piece_succ hz]; exact mem_image_of_mem _ h)

/-- From some depth on the first `q - 1` points of the critical orbit are not in the critical piece. -/
lemma exists_depth (C : RayCopy c q) : ∃ N, ∀ j, 1 ≤ j → j < q → (fc c)^[j] 0 ∉ C.base.piece (N + 1) 0 := by
  choose! N hN using C.least
  refine ⟨∑ j ∈ Finset.range q, N j, fun j h1 h2 h => hN j h1 h2 ?_⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h2)).trans (Nat.le_succ _))
  have h0 := C.zero_mem (∑ j ∈ Finset.range q, N j)
  rw [Nat.succ_eq_add_one] at hd
  rw [hd] at h h0
  exact C.base.piece_mono h0 h

/-- Two of the first `q` points after the critical point are in different pieces of the depths of the cycle. -/
lemma disjoint_pieces (C : RayCopy c q) {N : ℕ} (hN : ∀ j, 1 ≤ j → j < q → (fc c)^[j] 0 ∉ C.base.piece (N + 1) 0) {i j : ℕ} (hij : i < j) (hj : j < q) :
    Disjoint (C.base.piece (N + 1 + (q - 1 - j)) ((fc c)^[i + 1] 0)) (C.base.piece (N + 1 + (q - 1 - j)) ((fc c)^[j + 1] 0)) := by
  rw [disjoint_left]
  intro p hp hp'
  have h1 : (fc c)^[i + 1] 0 ∈ C.base.piece (N + 1 + (q - 1 - j)) ((fc c)^[j + 1] 0) := by
    rw [← C.base.piece_eq_of_mem hp', C.base.piece_eq_of_mem hp]
    exact C.base.mem_piece_self (C.orbit_mem _ i)
  have h2 := C.iterate_mem_piece _ h1
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, show q - 1 - j + (j + 1) = q by omega] at h2
  have h3 : (fc c)^[q] 0 ∈ C.base.piece (N + 1) 0 := C.ret _
  rw [C.base.piece_eq_of_mem h3] at h2
  exact hN _ (by omega) (by omega) h2

lemma neg_mem_piece (C : RayCopy c q) {n : ℕ} {z : ℂ} (h : z ∈ C.base.piece (n + 1) 0) : -z ∈ C.base.piece (n + 1) 0 := by
  have h1 : IsPreconnected ((fun z : ℂ => -z) '' C.base.piece (n + 1) 0) := isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn
  refine h1.subset_connectedComponentIn ⟨0, C.base.mem_piece_self (C.zero_mem n), neg_zero⟩ ?_ ⟨z, h, rfl⟩
  rintro _ ⟨p, hp, rfl⟩
  exact C.fam.toGraphFamily.neg_mem_domain C.mem C.pos (C.base.piece_subset_domain _ _ hp)

/-- Both halves of an angle at the critical value are angles at the critical point. -/
lemma half_mem_angles (C : RayCopy c q) (hc : c ∈ MandelbrotSet) {n : ℕ} {φ : ℝ} (h : 2 * φ ∈ C.angles n (fc c 0)) : φ ∈ C.angles (n + 1) 0 := by
  obtain ⟨s, hs, h⟩ := h
  have hs1 : 1 < √s := Real.lt_sqrt_of_sq_lt (by linarith)
  refine ⟨√s, hs1, ?_⟩
  have e : fc c (dynRay c φ √s) = dynRay c (2 * φ) s := by rw [fc_dynRay (eG_lt_of_one_lt hc hs1), Real.sq_sqrt (by linarith)]
  rw [← C.base.image_piece_succ (C.zero_mem n), ← e] at h
  obtain ⟨w, hw, hwe⟩ := h
  rcases fc_eq_fc_iff.1 hwe with rfl | rfl
  · exact hw
  · simpa using C.neg_mem_piece hw

/-- **The angles of the pieces on the critical orbit form a cycle.** -/
theorem cycle (C : RayCopy c q) (hc : c ∈ MandelbrotSet) (hq : 1 ≤ q) {N : ℕ} (hN : ∀ j, 1 ≤ j → j < q → (fc c)^[j] 0 ∉ C.base.piece (N + 1) 0) :
    Doubling.Cycle q fun j => C.angles (N + 1 + (q - 1 - j)) ((fc c)^[j + 1] 0) := by
  have mono : ∀ {i j : ℕ}, i ≤ j → C.angles (N + 1 + (q - 1 - i)) ((fc c)^[i + 1] 0) ⊆ C.angles (N + 1 + (q - 1 - j)) ((fc c)^[i + 1] 0) := fun {i j} h =>
    C.angles_mono (by omega) (C.orbit_mem _ i)
  refine ⟨fun j x hx k => C.angles_add_int hx k, fun j x hj hx => ?_, fun i j hi hj hij x hx y hy u hu v hv h1 h2 h3 h4 => ?_, fun i j hi hj hij x hx hx' => ?_, fun x hx => ?_⟩
  · have e : N + 1 + (q - 1 - j) = N + 1 + (q - 1 - (j + 1)) + 1 := by omega
    simp only [e] at hx
    have := C.two_mul_mem_angles hc hx
    rwa [← Function.iterate_succ_apply' (fc c)] at this
  · rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact C.angles_not_linked hc (C.disjoint_pieces hN h hj).symm hx hy (mono h.le hu) (mono h.le hv) h1 h2 h3 h4
    · exact C.angles_not_linked hc (C.disjoint_pieces hN h hi) (mono h.le hx) (mono h.le hy) hu hv h1 h2 h3 h4
  · have key : ∀ {i j : ℕ}, i < j → j < q → x ∈ C.angles (N + 1 + (q - 1 - i)) ((fc c)^[i + 1] 0) → x ∈ C.angles (N + 1 + (q - 1 - j)) ((fc c)^[j + 1] 0) → False :=
      fun {i j} h hj hx hx' => by
        have hL : 0 < C.ρ / 2 ^ (N + 1 + (q - 1 - j)) := div_pos C.pos (by positivity)
        obtain ⟨s, s1, s2⟩ := exists_between (Real.one_lt_exp_iff.2 hL)
        exact disjoint_left.1 (C.disjoint_pieces hN h hj) (C.ray_mem hc (mono h.le hx) s1 s2) (C.ray_mem hc hx' s1 s2)
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key h hj hx hx'
    · exact key h hi hx' hx
  · have h1 := C.half_mem_angles hc hx
    have h2 : C.angles (N + 1 + (q - 1 - 0) + 1) 0 ⊆ C.angles (N + 1) 0 := C.angles_mono (by omega) (C.zero_mem _)
    have h3 := h2 h1
    have h4 : (fc c)^[q] 0 ∈ C.base.piece (N + 1) 0 := C.ret _
    show x ∈ C.angles (N + 1 + (q - 1 - (q - 1))) ((fc c)^[q - 1 + 1] 0)
    rw [Nat.sub_self, Nat.add_zero, Nat.sub_add_cancel hq]
    obtain ⟨s, hs, h5⟩ := h3
    exact ⟨s, hs, by rwa [C.base.piece_eq_of_mem h4]⟩

/-- **The angles of a deep parameter piece of a copy of period `q` are within `2^{-(q-1)}` of one of two angles.** -/
theorem exists_two_centers (C : RayCopy c q) (hc : c ∈ MandelbrotSet) (hq : 1 ≤ q) :
    ∃ (n : ℕ) (a b : ℝ), ∀ θ r, 1 < r → paraRay θ r ∈ famParaPiece C.Γ C.ρ C.W n c →
      ∃ k : ℤ, |θ + k - a| ≤ 1 / 2 ^ (q - 1) ∨ |θ + k - b| ≤ 1 / 2 ^ (q - 1) := by
  obtain ⟨N, hN⟩ := C.exists_depth
  obtain ⟨a, b, hab⟩ := (C.cycle hc hq hN).exists_two_centers hq
  refine ⟨N + 1 + (q - 1) + q, a, b, fun θ r hr hP => ?_⟩
  have h1 : θ ∈ C.angles (N + 1 + (q - 1) + q) ((fc c)^[0 + 1] 0) := ⟨r, hr, by
    rw [zero_add, Function.iterate_one, fc_zero_eq]
    exact C.fam.toGraphFamily.ray_mem_famPiece C.rays C.pos hc hr hP⟩
  refine hab θ (C.angles_mono (by omega) (C.orbit_mem _ 0) h1) ?_
  -- `q` steps lead back to the critical value
  obtain ⟨s, hs, h2⟩ := h1
  have h3 := C.iterate_mem_piece q h2
  rw [iterate_dynRay c q θ s (eG_lt_of_one_lt hc hs), ← Function.iterate_add_apply, show q + (0 + 1) = 1 + q by omega, Function.iterate_add_apply] at h3
  refine ⟨s ^ 2 ^ q, one_lt_pow₀ hs (by positivity), ?_⟩
  have h4 : (fc c)^[q] 0 ∈ C.base.piece (N + 1 + (q - 1) + 1) 0 := C.ret _
  have h5 : (fc c)^[1] ((fc c)^[q] 0) ∈ C.base.piece (N + 1 + (q - 1)) ((fc c)^[1] 0) := C.iterate_mem_piece 1 h4
  rwa [C.base.piece_eq_of_mem h5] at h3

/-! ## The frontier of a copy -/

/-- The frontier of a parameter piece has finitely many points in `M`. -/
lemma finite_frontier (C : RayCopy c q) (n : ℕ) : (MandelbrotSet ∩ frontier (famParaPiece C.Γ C.ρ C.W n c)).Finite := by
  refine ((finite_tailP (n + 0) C.one_le).union C.finite).subset fun x hx => ?_
  rcases C.bound ⟨closure_mono (fun y hy => (connectedComponentIn_subset (famParaDom C.Γ C.ρ C.W n) c hy).1) (frontier_subset_closure hx.2), hx.1⟩ with hxW | hxY
  · exact .inl (C.fam.falls_of_frontier C.rep C.pos hx.1 hxW hx.2).1
  · exact .inr hxY

/-- **The frontier of a copy is in the frontier of `M`.** -/
theorem frontier_subset (C : RayCopy c q) : frontier C.carrier ⊆ frontier MandelbrotSet := by
  intro x hx
  have hxK : x ∈ C.carrier := C.isCompact.isClosed.frontier_subset hx
  refine ⟨subset_closure (C.subset_mandelbrot hxK), fun hxi => hx.2 ?_⟩
  set V := connectedComponentIn (interior MandelbrotSet) x with hV
  have hVo : IsOpen V := isOpen_interior.connectedComponentIn
  have hxV : x ∈ V := mem_connectedComponentIn hxi
  have hVM : V ⊆ MandelbrotSet := (connectedComponentIn_subset _ _).trans interior_subset
  refine mem_interior.2 ⟨V, fun y hy => mem_iInter.2 fun n => ?_, hVo, hxV⟩
  set P := famParaPiece C.Γ C.ρ C.W n c with hP
  have hPo : IsOpen P := C.fam.isOpen_famParaPiece n
  have hF := C.finite_frontier n
  have hc1 : IsPreconnected (V \ (MandelbrotSet ∩ frontier P)) := IsPreconnected.diff_finite_of_isOpen hVo isPreconnected_connectedComponentIn hF
  -- an open set that is not empty has a point off a finite set
  have hne : ∀ {O F : Set ℂ}, IsOpen O → O.Nonempty → F.Finite → (O \ F).Nonempty := fun {O F} hO hOn hFf => by
    obtain ⟨p, hp⟩ := hOn
    exact ((infinite_of_mem_nhds p (hO.mem_nhds hp)).sdiff hFf).nonempty
  have h1 : (V ∩ P).Nonempty := mem_closure_iff.1 (mem_iInter.1 hxK n) V hVo hxV
  obtain ⟨p, ⟨hpV, hpP⟩, hpF⟩ := hne (hVo.inter hPo) h1 hF
  have h2 : V \ (MandelbrotSet ∩ frontier P) ⊆ P := by
    refine hc1.subset_left_of_subset_union hPo isClosed_closure.isOpen_compl (disjoint_left.2 fun z hz hz' => hz' (subset_closure hz)) (fun z hz => ?_) ⟨p, ⟨hpV, hpF⟩, hpP⟩
    by_cases hzP : z ∈ P
    · exact .inl hzP
    · exact .inr fun hzc => hz.2 ⟨hVM hz.1, by rw [hPo.frontier_eq]; exact ⟨hzc, hzP⟩⟩
  refine mem_closure_iff.2 fun O hO hyO => ?_
  obtain ⟨z, ⟨hzO, hzV⟩, hzF⟩ := hne (hO.inter hVo) ⟨y, hyO, hy⟩ hF
  exact ⟨z, hzO, h2 ⟨hzV, hzF⟩⟩

end RayCopy

/-! ## The diameter -/

/-- A line through a point of a compact set meets the frontier of the set. -/
lemma exists_frontier_on_line {K : Set ℂ} (hK : IsCompact K) {z w : ℂ} (hz : z ∈ K) (hw : ‖w‖ = 1) : ∃ s : ℝ, z + s * w ∈ frontier K := by
  have hg : Continuous fun s : ℝ => z + s * w := by fun_prop
  by_contra hno
  push Not at hno
  have h0 : z ∈ interior K := by_contra fun hi => hno 0 (by rw [Complex.ofReal_zero, zero_mul, add_zero]; exact ⟨subset_closure hz, hi⟩)
  have h1 : range (fun s : ℝ => z + s * w) ⊆ interior K := by
    refine (isPreconnected_range hg).subset_left_of_subset_union isOpen_interior hK.isClosed.isOpen_compl
      (disjoint_left.2 fun a ha ha' => ha' (interior_subset ha)) ?_ ⟨z, ⟨0, by simp⟩, h0⟩
    rintro _ ⟨s, rfl⟩
    by_cases hsK : z + s * w ∈ K
    · exact .inl (by_contra fun hi => hno s ⟨subset_closure hsK, hi⟩)
    · exact .inr hsK
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (hK.isBounded.subset (h1.trans interior_subset))
  have h2 := hB _ ⟨‖z‖ + |B| + 1, rfl⟩
  have h3 : ‖((‖z‖ + |B| + 1 : ℝ) : ℂ) * w‖ = ‖z‖ + |B| + 1 := by
    rw [norm_mul, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
  have h4 := norm_sub_le (z + ((‖z‖ + |B| + 1 : ℝ) : ℂ) * w) z
  rw [add_sub_cancel_left, h3] at h4
  linarith [le_abs_self B]

/-- **A connected compact set whose frontier is in two discs of radius `ε`, up to a finite set, has a diameter at most `4 ε`.** -/
theorem diam_le_of_frontier {K F : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K) (hF : F.Finite) {p₁ p₂ : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : frontier K ⊆ F ∪ closedBall p₁ ε ∪ closedBall p₂ ε) : diam K ≤ 4 * ε := by
  refine diam_le_of_forall_dist_le (by linarith) fun u hu v hv => ?_
  rcases eq_or_ne u v with rfl | huv
  · rw [dist_self]; linarith
  -- the projection to the line through `u` and `v`
  set e : ℂ := (starRingEnd ℂ) (v - u) / ‖v - u‖ with he
  have hd : 0 < ‖v - u‖ := norm_pos_iff.2 (sub_ne_zero.2 huv.symm)
  have hen : ‖e‖ = 1 := by rw [he, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self hd.ne']
  let l : ℂ → ℝ := fun z => (e * z).re
  have hl : Continuous l := by fun_prop
  have hl1 : ∀ z w, |l z - l w| ≤ dist z w := fun z w => by
    have : l z - l w = (e * (z - w)).re := by simp only [l, mul_sub, Complex.sub_re]
    rw [this, dist_eq_norm]
    calc |(e * (z - w)).re| ≤ ‖e * (z - w)‖ := Complex.abs_re_le_norm _
      _ = ‖z - w‖ := by rw [norm_mul, hen, one_mul]
  have hluv : l v - l u = dist u v := by
    have h1 : l v - l u = (e * (v - u)).re := by simp only [l, mul_sub, Complex.sub_re]
    have h2 : e * (v - u) = ((‖v - u‖ : ℝ) : ℂ) := by
      rw [he, div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      field_simp
    rw [h1, h2, Complex.ofReal_re, dist_comm, dist_eq_norm]
  -- every line that is orthogonal to it between `u` and `v` meets the frontier
  have hsub : Icc (l u) (l v) ⊆ l '' F ∪ Icc (l p₁ - ε) (l p₁ + ε) ∪ Icc (l p₂ - ε) (l p₂ + ε) := by
    intro t ht
    obtain ⟨z, hz, hzt⟩ := hKc.intermediate_value hu hv hl.continuousOn ht
    have hee : e * (starRingEnd ℂ) e = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hen]; simp
    obtain ⟨s, hs⟩ := exists_frontier_on_line hK hz (w := I * (starRingEnd ℂ) e) (by rw [norm_mul, RCLike.norm_conj, hen, Complex.norm_I, one_mul])
    have hgl : l (z + s * (I * (starRingEnd ℂ) e)) = t := by
      have h1 : e * (z + s * (I * (starRingEnd ℂ) e)) = e * z + s * I * (e * (starRingEnd ℂ) e) := by ring
      show (e * (z + s * (I * (starRingEnd ℂ) e))).re = t
      rw [h1, hee, ← hzt, mul_one, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    generalize z + s * (I * (starRingEnd ℂ) e) = g at hs hgl
    have hball : ∀ {p : ℂ}, g ∈ closedBall p ε → t ∈ Icc (l p - ε) (l p + ε) := fun {p} hp => by
      have := abs_le.1 ((hl1 g p).trans (mem_closedBall.1 hp))
      rw [hgl] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    rcases h hs with (h1 | h1) | h1
    · exact .inl (.inl ⟨_, h1, hgl⟩)
    · exact .inl (.inr (hball h1))
    · exact .inr (hball h1)
  have hvol := (measure_mono (μ := volume) hsub).trans ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
  rw [(hF.image l).measure_zero, zero_add, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith),
    ENNReal.ofReal_le_ofReal_iff (by linarith)] at hvol
  linarith

/-! ## The converse -/

/-- **MLC implies the necklace statement by rays.** The proof uses nothing of the external project. -/
theorem rayNecklace_of_locallyConnectedSpace (h : LocallyConnectedSpace MandelbrotSet) : RayNecklace := by
  intro c hc _ ε hε
  obtain ⟨L, hLc, hL1, hLf, hLl⟩ := exists_landing_map h
  have hLz : ∀ (k : ℤ) (θ : ℝ), L (θ + k) = L θ := fun k θ => by
    have hp : Function.Periodic L 1 := hL1
    simpa using hp.int_mul k θ
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (-1 : ℝ) 2) hLc.continuousOn) (ε / 8) (by linarith)
  -- the oscillation of `L` at the scale `δ`
  have hosc : ∀ s t : ℝ, |s - t| < min δ 1 → dist (L s) (L t) < ε / 8 := fun s t hst => by
    have h1 := Int.floor_le t
    have h2 := Int.lt_floor_add_one t
    have h3 := abs_lt.1 (hst.trans_le (min_le_right _ _))
    rw [← hLz (-⌊t⌋) s, ← hLz (-⌊t⌋) t]
    push_cast
    refine hu _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ ?_
    rw [Real.dist_eq, show s + -(⌊t⌋ : ℝ) - (t + -⌊t⌋) = s - t by ring]
    exact hst.trans_le (min_le_left _ _)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (lt_min hδ one_pos) (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨m + 1, fun q hq C => ?_⟩
  obtain ⟨n, a, b, hab⟩ := C.exists_two_centers hc (by omega)
  have hq2 : (1 : ℝ) / 2 ^ (q - 1) < min δ 1 := by
    rw [← one_div_pow]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_lt hm
  have key : diam C.carrier ≤ 4 * (ε / 8) := by
    refine diam_le_of_frontier C.isCompact C.isPreconnected (C.finite_frontier n) (p₁ := L a) (p₂ := L b) (by linarith) fun x hx => ?_
    have hxK := C.isCompact.isClosed.frontier_subset hx
    have hPo : IsOpen (famParaPiece C.Γ C.ρ C.W n c) := C.fam.isOpen_famParaPiece n
    by_cases hxP : x ∈ famParaPiece C.Γ C.ρ C.W n c
    swap
    · exact .inl (.inl ⟨C.subset_mandelbrot hxK, by rw [hPo.frontier_eq]; exact ⟨mem_iInter.1 hxK n, hxP⟩⟩)
    have hxM := C.frontier_subset hx
    rw [← hLf] at hxM
    obtain ⟨θ, -, rfl⟩ := hxM
    obtain ⟨r, hr, hr1⟩ := (((hLl θ).eventually (hPo.mem_nhds hxP)).and self_mem_nhdsWithin).exists
    obtain ⟨k, hk⟩ := hab θ r hr1 hr
    rw [← hLz k θ]
    rcases hk with hk | hk
    · exact .inl (.inr (hosc _ _ (hk.trans_lt hq2)).le)
    · exact .inr (hosc _ _ (hk.trans_lt hq2)).le
  linarith

/-- **The necklace statement by rays is equivalent to MLC**, with nothing of the external project in either direction. -/
theorem rayNecklace_iff_locallyConnected : RayNecklace ↔ LocallyConnectedSpace MandelbrotSet :=
  ⟨locallyConnectedSpace_of_rayNecklace, rayNecklace_of_locallyConnectedSpace⟩

end

end MLC.Quadratic
