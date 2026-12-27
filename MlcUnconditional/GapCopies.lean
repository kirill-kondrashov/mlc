import MlcUnconditional.GapSequence
import MlcUnconditional.FrameTimes
import MlcUnconditional.EnergyPieces

/-!
# Copies with a large gap in the periods are small

**`small_of_gap`**: for all `D` and `δ > 0` there is `Q`: a copy by rays of period `q ≥ Q` at `c ∈ M` has diameter `< δ`, if `c` has no puzzle period `q'` with `D < q' < q`. There is no hypothesis on `M`.

* `small_of_prime`: the case `D = 1`. The prime copies of large period are small. This is `finite_large` of `LargeCopies.lean`, for the copies by rays and primitive and satellite copies at the same time.
* `small_of_fast`: a nest of copies shrinks, if for every `k` it has a level with `Q (q_m) k ≤ q_{m+1}`. The function `Q` depends on the period only.

The proof is step 5 of `docs/plans/gap_copies.md`. Large copies accumulate on a continuum `A` with a frame at a point `a ∈ A` (`GapSequence.lean`, `Frame.lean`). For the copies near `a` the frame gives parameter pieces with a bounded number of critical returns (`Frame.exists_time`), so functions `u_i` with one energy bound that are `1` on the copy near `a`
and `0` on `A` near `a`: the return of the frame holds on `A` at every depth, and not at the depth at which the critical orbit of the copy escapes. As both sets cross an annulus of large modulus about `a`, this contradicts `log_le_energy`.

The two cases of the time are from Dudko's proof that the decorations of a copy shrink (arXiv:1004.0633). Nothing of the external project is imported.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ENNReal

namespace MLC.Necklace

open Quadratic

noncomputable section

/-- A connected set with two points is in the closure of its part off a finite set. -/
lemma subset_closure_diff {K T : Set ℂ} (hK : IsPreconnected K) (hK2 : ¬ K.Subsingleton) (hT : T.Finite) : K ⊆ closure (K \ T) := fun w hw => by
  by_contra hcon
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl w hcon
  obtain ⟨y, hy, hyw⟩ : ∃ y ∈ K, y ≠ w := by
    by_contra hno
    push Not at hno
    exact hK2 fun x hx y hy => (hno x hx).trans (hno y hy).symm
  refine not_countable_of_values (S := T) (f := fun z => dist z w) (lt_min hε (dist_pos.2 hyw)) (fun t ht => ?_) hT.countable
  obtain ⟨z, hz, e⟩ := hK.intermediate_value hw hy (f := fun z => dist z w) (by fun_prop) (show t ∈ Icc (dist w w) (dist y w) from ⟨by rw [dist_self]; exact ht.1.le, (ht.2.trans_le (min_le_right _ _)).le⟩)
  have e : dist z w = t := e
  refine ⟨z, by_contra fun hzT => h (mem_ball.2 ?_) (subset_closure ⟨hz, hzT⟩), e⟩
  rw [e]; exact ht.2.trans_le (min_le_left _ _)

namespace Frame

/-- The critical point is in all the domains of the frame at a regular parameter. -/
lemma dom_zero_of_reg {a : ℂ} (F : Frame a) (h0 : Reg a 0) (hrep : ∀ q, 1 ≤ q → ∀ p, (fc a)^[q] p = p → 1 < ‖deriv ((fc a)^[q]) p‖) (N : ℕ) : (a, (0 : ℂ)) ∈ famDom (sysGraph F.τ F.η) 1 N := by
  obtain ⟨E, A, h⟩ := F.sysJ a F.hcW
  have hG0 : green_function a 0 = 0 := (green_function_eq_zero_iff_mem_K a 0).2 (zero_mem_K F.hcM)
  refine mem_famDom_iff.2 ⟨by rw [hG0]; positivity, fun hN => ?_⟩
  rw [h.graph_eq] at hN
  obtain ⟨i, e | ⟨s, hs, e⟩⟩ := hN
  · have h2 : ∀ n, (fc a)^[n] (A i) = A (F.τ^[n] i) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, h.fixed, Function.iterate_succ_apply']
    have h3 : (fc a)^[F.r] (A i) = A i := by rw [h2, F.hτ]
    exact h0.2 N F.r F.hr (by rw [e, h3]) (by rw [e]; exact hrep _ F.hr _ h3)
  · have h1 := PuzzleBase.green_iterate (c := a) N 0
    rw [e, h.green i hs, hG0, mul_zero] at h1
    exact (Real.log_pos hs).ne' h1

/-- The data of one copy near the point `a` of the frame. -/
structure Data {a : ℂ} (F : Frame a) {c : ℂ} {q : ℕ} (C : RayCopy c q) (M : ℕ) (x : ℂ) (h t n : ℕ) : Prop where
  mem : ∀ m, x ∈ C.para m
  memM : x ∈ MandelbrotSet
  memW : x ∈ F.W
  dom : ∀ N, (x, (0 : ℂ)) ∈ famDom (sysGraph F.τ F.η) 1 N
  esc : (fc x)^[F.q] 0 ∉ F.pG (h + 1) x 0
  le : h + F.q ≤ t
  deep : C.para n ⊆ famParaPiece (sysGraph F.τ F.η) 1 F.W (M + t) x
  offP : ∀ w ∈ C.para n, w ∈ MandelbrotSet → ∀ j ∈ F.P, critF t w ∉ F.cJ M w j
  count : (∀ hW : x ∈ F.W, critCount (F.FG.toGraphFamily.base hW one_pos) 0 t x ≤ 2 * M + F.q + 2) ∨
    (∀ hW : x ∈ F.W, critCount (F.FJ.toGraphFamily.base hW one_pos) 0 t x ≤ 2 * M + F.q + 2) ∧ ∀ w ∈ C.para n, w ∈ MandelbrotSet → ∀ k ∉ F.P, critF t w ∉ F.cJ M w k

/-- **The data exist** for a copy of a period larger than the periods of the frame, if its center has no puzzle period `F.q`. -/
theorem exists_data {a : ℂ} (F : Frame a) {c : ℂ} {q : ℕ} (C : RayCopy c q) (hc : c ∈ MandelbrotSet) (hr : F.r < q) (hp : F.p < q) (hno : ¬ PuzzlePeriod c F.q) {M : ℕ} (hM : 1 ≤ M) {x : ℂ} (hx : ∀ m, x ∈ C.para m)
    (hxM : x ∈ MandelbrotSet) (hxW : x ∈ F.W) (h1 : ∀ j ∈ F.P, (0 : ℂ) ∉ F.cJ M x j) (h2 : ∀ j ∈ F.P, ∀ k ∉ F.P, Disjoint (F.cJ (M - 1) x j) (F.cJ (M - 1) x k))
    (h3 : ∀ r, 0 < r → r < F.q → (fc x)^[r] 0 ∉ F.pG M x 0) (h4 : (fc x)^[F.q] 0 ∈ F.pG (M + F.q) x 0) : ∃ h t n, F.Data C M x h t n := by
  have hq : 1 ≤ q := by omega
  have := F.fin
  have GJ := F.FJ.toGraphFamily
  have hdeep := fun N => C.subset_famParaPiece hc hq F.hr hr F.hη F.hτ (ρ := 1) one_pos N
  have hsysJ : ∀ y ∈ F.W, ∃ E A, RaySystem y F.τ F.η E A := F.sysJ
  have hdx : ∀ N, (x, x) ∈ famDom (sysGraph F.τ F.η) 1 N := fun N => by
    obtain ⟨n₀, hn₀⟩ := hdeep N
    exact (connectedComponentIn_subset _ _ (hn₀ n₀ le_rfl F.W GJ hsysJ F.conv ⟨x, hx _, hxW⟩ x (hx _) (hx _))).2
  have hd0 : ∀ N, (x, (0 : ℂ)) ∈ famDom (sysGraph F.τ F.η) 1 N := fun N => GJ.mem_of_succ hxW one_pos (by
    have h5 := hdx N
    unfold famDom at h5 ⊢
    simp only [mem_ofPred_eq, Function.iterate_succ_apply] at h5 ⊢
    rwa [show fc x 0 = x from fc_zero_eq x])
  -- the returns
  have hret : ∀ X, ∃ T, X ≤ T ∧ (fc x)^[T] 0 ∈ F.pJ M x 0 := fun X => by
    obtain ⟨m₀, hm₀⟩ := C.not_mem_graph hq F.hr hr (θ := F.η) F.hτ M
    obtain ⟨m₁, hm₁⟩ := pow_unbounded_of_one_lt (2 ^ M * C.ρ) (one_lt_two (α := ℝ))
    set m := max m₀ m₁ with hm
    have h5 : famPiece C.Γ C.ρ m x 0 ⊆ F.pJ M x 0 := by
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (C.orbit_mem_at (hx m) (k := 0) (m := m) (by omega))) fun z hz => ?_
      refine mem_famDom_iff.2 ⟨?_, hm₀ m (le_max_left _ _) m le_rfl x (hx m) hxM (hsysJ x hxW) z hz⟩
      have h6 : green_function x z < C.ρ / 2 ^ m := (mem_famDom_iff.1 (connectedComponentIn_subset {w | (x, w) ∈ famDom C.Γ C.ρ m} _ hz)).1
      refine h6.trans ?_
      have h7 : (2 : ℝ) ^ m₁ ≤ 2 ^ m := pow_le_pow_right₀ one_le_two (le_max_right _ _)
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact ⟨q * X, Nat.le_mul_of_pos_left _ hq, h5 (C.ret_mul_at hq (hx _) X m le_rfl)⟩
  -- the escape
  set B := F.FG.toGraphFamily.base hxW one_pos with hB
  have hesc : ¬ ∀ N, (fc x)^[F.q] 0 ∈ F.pG N x 0 := fun hall => hno (C.puzzlePeriod_of_mem hc hq hx hxM F.hn F.hp hp one_pos F.hθ F.hper (F.sysG x hxW) F.one_lt.le hall fun j hj hj' => ⟨M, h3 j hj hj'⟩)
  push Not at hesc
  obtain ⟨h, hh2, hh3⟩ : ∃ h, (fc x)^[F.q] 0 ∉ B.piece (h + 1) 0 ∧ (fc x)^[F.q] 0 ∈ B.piece h 0 := by
    classical
    have hf := Nat.find_spec hesc
    have hgt : M + F.q < Nat.find hesc := by
      by_contra hle
      exact hf (B.mem_piece_of_le (not_lt.1 hle) h4)
    refine ⟨Nat.find hesc - 1, by rw [Nat.sub_add_cancel (by omega)]; exact hf, ?_⟩
    exact not_not.1 (Nat.find_min hesc (m := Nat.find hesc - 1) (by omega))
  obtain ⟨t, ht1, ht2, ht3⟩ := F.exists_time hxW hM hd0 h1 h2 h3 hh3 hh2 hret
  -- a deep piece of the copy, with small potentials
  obtain ⟨s₀, hs₀, v, hv⟩ := F.exists_marks_gt M
  obtain ⟨n₀, hn₀⟩ := hdeep (M + t)
  obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt (C.ρ / Real.log s₀) (one_lt_two (α := ℝ))
  set n := max n₀ n₁ with hn
  have hsub : C.para n ⊆ famParaPiece (sysGraph F.τ F.η) 1 F.W (M + t) x := hn₀ n (le_max_left _ _) F.W GJ hsysJ F.conv ⟨x, hx _, hxW⟩ x (hx _)
  have hsubD : ∀ y ∈ C.para n, y ∈ F.W ∧ (y, y) ∈ famDom (sysGraph F.τ F.η) 1 (M + t) := fun y hy => connectedComponentIn_subset _ _ (hsub hy)
  have hpot : ∀ y ∈ C.para n, eG y < s₀ := fun y hy => by
    have h5 : green_function y y < C.ρ / 2 ^ n := (mem_famDom_iff.1 (connectedComponentIn_subset _ _ hy).2).1
    have h6 := PuzzleBase.green_fc (c := y) 0
    rw [fc_zero_eq] at h6
    have hl := Real.log_pos hs₀
    have h7 : (2 : ℝ) ^ n₁ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (le_max_right _ _)
    have h8 : C.ρ / 2 ^ n < Real.log s₀ := by
      rw [div_lt_iff₀ hl] at hn₁
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    unfold eG
    rw [← Real.lt_log_iff_exp_lt (by linarith)]
    linarith [green_function_nonneg y 0]
  -- the corners do not change over the piece
  have hcorner : ∀ j, critF t x ∉ F.cJ M x j → ∀ w ∈ C.para n, critF t w ∉ F.cJ M w j := fun j hj w hw hmem => by
    have hv' := fun y (hy : y ∈ C.para n) => hv j y (hsubD y hy).1 (hpot y hy)
    have hdom : ∀ y ∈ C.para n, (y, y) ∈ famDom (sysGraph F.τ F.η) 1 M := fun y hy =>
      antitone_nat_of_succ_le (f := fun m => {z | (y, z) ∈ famDom (sysGraph F.τ F.η) 1 m}) (fun m z hz => GJ.mem_of_succ (hsubD y hy).1 one_pos hz) (Nat.le_add_right M t) (hsubD y hy).2
    refine hj ?_
    rw [((hv' x (hx n)).2 M le_rfl).2]
    rw [((hv' w hw).2 M le_rfl).2] at hmem
    exact mem_piece_const GJ one_pos isPreconnected_connectedComponentIn (fun y hy => (hsubD y hy).1) (u := v j) (v := critF t) (fun y hy => (hv' y hy).1) (fun y _ => (differentiable_critF t).continuous.continuousAt)
      hdom (fun y hy => ((hv' y hy).2 M le_rfl).1) (fun y hy => critF_mem_famDom.2 (hsubD y hy).2) hw (hx n) hmem
  exact ⟨h, t, n, hx, hxM, hxW, hd0, hh2, ht1, hsub, fun w hw _ j hj => hcorner j (ht2 j hj) w hw,
    ht3.imp (fun h _ => h) fun h => ⟨fun _ => h.1, fun w hw _ k hk => hcorner k (h.2 k hk) w hw⟩⟩

/-- **Separating functions for one class of copies.** -/
theorem exists_separators {a : ℂ} (F : Frame a) {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop} (FΓ : GraphFamily F.W Γ Θ) (hΓ₂ : ∀ x ∈ F.W, Γ x ⊆ sysGraph F.τ F.η x) {ι : Type*} {c : ι → ℂ} {q : ι → ℕ} (C : ∀ i, RayCopy (c i) (q i))
    {M : ℕ} {x : ι → ℂ} {h t n : ι → ℕ} (hd : ∀ i, F.Data (C i) M (x i) (h i) (t i) (n i)) {s : ℝ} (hsW : closedBall a s ⊆ F.W) {B : ℕ} (hcount : ∀ i, ∀ hW : x i ∈ F.W, critCount (FΓ.base hW one_pos) 0 (t i) (x i) ≤ B)
    (hav : ∀ w ∈ closedBall a s, w ∈ MandelbrotSet → ∀ u ∈ Γ w, green_function w u = 0 → ∀ᶠ q : ℂ × ℂ in 𝓝 (w, u), ∀ i, ∀ w' ∈ (C i).para (n i) ∩ MandelbrotSet, q ≠ (w', critF (t i) w')) :
    ∃ E : ℝ≥0∞, E ≠ ⊤ ∧ ∀ i, ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ (∀ w ∈ (C i).para (n i) ∩ MandelbrotSet, dist w a < s → u w = 1) ∧ (∀ w ∉ famParaPiece Γ 1 F.W (0 + t i) (x i), u w = 0) ∧
      ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ≤ E := by
  have hdomΓ : ∀ y ∈ F.W, ∀ N, (y, y) ∈ famDom (sysGraph F.τ F.η) 1 N → (y, y) ∈ famDom Γ 1 N := fun y hy N h => ⟨h.1, fun h' => h.2 (hΓ₂ y hy h')⟩
  have hfam := paraFamily_of_pieces (N := 0) (B := B) FΓ F.hWr one_pos (x := x) (τ := t) (fun i => (hd i).memM) (fun i => (hd i).memW) (fun i N => hdomΓ _ (hd i).memW N (value_mem_famDom (hd i).dom N)) fun i => hcount i (hd i).memW
  obtain ⟨A₀, hA₀, hA₀T, hA₀g⟩ := exists_compact_of_avoid (ρ := 1) one_pos (K := fun i => (C i).para (n i) ∩ MandelbrotSet) (t := t) (fun i => inter_subset_right) hsW (Γ := Γ) hav
  obtain ⟨E, hE, hsep⟩ := hfam.exists_separator hA₀ hA₀T
  refine ⟨E, hE, fun i => ?_⟩
  obtain ⟨u, u1, u2, u3, u4⟩ := hsep i
  refine ⟨u, u1, fun w hw hws => u2 w ?_ (hA₀g i w hw hws), u3, u4⟩
  -- the deep piece is in the parameter piece of `Γ`
  have h1 : {z | z ∈ F.W ∧ (z, z) ∈ famDom (sysGraph F.τ F.η) 1 (M + t i)} ⊆ {z | z ∈ F.W ∧ (z, z) ∈ famDom Γ 1 (0 + t i)} := fun z hz => ⟨hz.1, hdomΓ z hz.1 _ (by
    refine antitone_nat_of_succ_le (f := fun m => {y | (z, y) ∈ famDom (sysGraph F.τ F.η) 1 m}) (fun m y hy => F.FJ.toGraphFamily.mem_of_succ hz.1 one_pos hy) (show 0 + t i ≤ M + t i by omega) hz.2)⟩
  exact connectedComponentIn_mono _ h1 ((hd i).deep hw.1)

end Frame

/-- **There is no sequence of large copies with gaps in the periods.** -/
theorem false_of_gapSeq {D : ℕ} {δ : ℝ} (hδ : 0 < δ) (S : GapSeq D δ) : False := by
  obtain ⟨a, ha, hcl, hrep, h0, hns⟩ := S.exists_regular hδ
  have haM := S.limit_subset ha
  obtain ⟨F, hFD⟩ := exists_frame_gt haM hcl h0 hrep hns D
  have := F.fin
  have GG := F.FG.toGraphFamily
  have GJ := F.FJ.toGraphFamily
  have hd0 := F.dom_zero_of_reg h0 hrep
  obtain ⟨M, hM, s₁, hs₁, hsW₁, hdepth₁⟩ := F.exists_depth hd0
  set s := min s₁ (δ / 3) with hs
  have hs0 : 0 < s := lt_min hs₁ (by linarith)
  have hsδ : s ≤ δ / 3 := min_le_right _ _
  have hss : closedBall a s ⊆ closedBall a s₁ := closedBall_subset_closedBall (min_le_left _ _)
  have hsW : closedBall a s ⊆ F.W := hss.trans hsW₁
  -- a copy that comes near `a` leaves the disc
  have hfar : ∀ i, ∀ r ≤ δ / 3, ∃ y ∈ S.K i, r ≤ dist y a := fun i r hr => by
    by_contra hcon
    push Not at hcon
    have h1 : diam (S.K i) ≤ 2 * (δ / 3) := diam_le_of_subset_closedBall (by linarith) fun y hy => mem_closedBall.2 ((hcon y hy).le.trans hr)
    linarith [S.big i]
  -- the data of the copies near `a`
  let good : ℕ → Prop := fun i => F.r < S.q i ∧ F.p < S.q i ∧ F.q < S.q i ∧ (S.K i ∩ ball a s).Nonempty
  have hdata : ∀ i, good i → ∃ (x : ℂ) (h t n : ℕ), F.Data (S.C i) M x h t n := fun i ⟨hr, hp, hq, y, hyK, hys⟩ => by
    obtain ⟨x, ⟨hxK, hxs⟩, hx⟩ : ∃ x ∈ S.K i ∩ ball a s, ∀ m, x ∈ (S.C i).para m := by
      by_contra hcon
      push Not at hcon
      obtain ⟨z, hz, hzs⟩ := hfar i s hsδ
      refine not_countable_of_values (S := S.K i ∩ ball a s) (f := fun z => dist z a) (mem_ball.1 hys) (fun t ht => ?_) ((S.C i).countable_diff.mono fun x (hx : x ∈ S.K i ∩ ball a s) => (⟨hx.1, not_forall.2 (hcon x hx)⟩ : x ∈ S.K i ∧ ¬ ∀ n, x ∈ (S.C i).para n))
      obtain ⟨w, hw, e⟩ := (S.C i).isPreconnected.intermediate_value hyK hz (f := fun z => dist z a) (by fun_prop) (show t ∈ Icc (dist y a) (dist z a) from ⟨ht.1.le, ht.2.le.trans hzs⟩)
      have e : dist w a = t := e
      exact ⟨w, ⟨hw, by rw [mem_ball, e]; exact ht.2⟩, e⟩
    have hxM := S.K_subset i hxK
    have hxb : x ∈ closedBall a s := ball_subset_closedBall hxs
    obtain ⟨h1, h2, h3, h4⟩ := hdepth₁ x (hss hxb) hxM
    exact ⟨x, F.exists_data (S.C i) (S.mem i) hr hp (fun h => by rcases S.gap i _ h with h | h <;> omega) hM hx hxM (hsW hxb) h1 h2 h3 h4⟩
  choose! x h t n hd using hdata
  have hvalD : ∀ i, good i → ∀ w ∈ (S.C i).para (n i), (w, critF (t i) w) ∈ famDom (sysGraph F.τ F.η) 1 M := fun i hi w hw => critF_mem_famDom.2 (connectedComponentIn_subset _ _ ((hd i hi).deep hw)).2
  -- the two classes
  let ι₁ := {i // good i ∧ ∀ hW : x i ∈ F.W, critCount (GG.base hW one_pos) 0 (t i) (x i) ≤ 2 * M + F.q + 2}
  let ι₂ := {i // good i ∧ (∀ hW : x i ∈ F.W, critCount (GJ.base hW one_pos) 0 (t i) (x i) ≤ 2 * M + F.q + 2) ∧ ∀ w ∈ (S.C i).para (n i), w ∈ MandelbrotSet → ∀ k ∉ F.P, critF (t i) w ∉ F.cJ M w k}
  obtain ⟨E₁, hE₁, hu₁⟩ := F.exists_separators GG F.sub (ι := ι₁) (fun i => S.C i) (fun i => hd i i.2.1) hsW (fun i => i.2.2) fun w hw hwM u hu hu0 => by
    filter_upwards [F.nearG w (hsW hw) hwM u hu hu0 M] with q hq i w' hw' e
    subst e
    obtain ⟨j, hj, hmem⟩ := hq hw'.2 (hvalD i i.2.1 w' hw'.1)
    exact (hd i i.2.1).offP w' hw'.1 hw'.2 j hj hmem
  obtain ⟨E₂, hE₂, hu₂⟩ := F.exists_separators GJ (fun _ _ => Subset.rfl) (ι := ι₂) (fun i => S.C i) (fun i => hd i i.2.1) hsW (fun i => i.2.2.1) fun w hw hwM u hu hu0 => by
    rcases F.nearJ w (hsW hw) hwM u hu hu0 M with hn | hn
    · filter_upwards [hn] with q hq i w' hw' e
      subst e
      obtain ⟨j, hj, hmem⟩ := hq hw'.2 (hvalD i i.2.1 w' hw'.1)
      exact (hd i i.2.1).offP w' hw'.1 hw'.2 j hj hmem
    · filter_upwards [hn] with q hq i w' hw' e
      subst e
      obtain ⟨j, hj, hmem⟩ := hq hw'.2 (hvalD i i.2.1 w' hw'.1)
      exact i.2.2.2 w' hw'.1 hw'.2 j hj hmem
  -- the limit set is off the parameter pieces, near `a`
  have hoff : ∀ i, good i → ∀ b ∈ S.limit, b ∉ famParaPiece (sysGraph F.σ F.θ) 1 F.W (0 + t i) (x i) := fun i hi b hb hmem => by
    have hVo : IsOpen (famParaPiece (sysGraph F.σ F.θ) 1 F.W (0 + t i) (x i)) := F.FG.isOpen_famParaPiece _
    have hq1 := F.one_lt
    have hqe : F.q - 1 + 1 = F.q := by omega
    have hO : ∀ᶠ y in 𝓝 a, y ∈ F.W ∧ (fc y)^[F.q] 0 ∈ F.pG (h i + 1) y 0 := by
      have h5 : Continuous fun y : ℂ => (y, (0 : ℂ), (fc y)^[F.q] 0) := continuous_id.prodMk (continuous_const.prodMk ((continuous_iterate_joint F.q).comp (continuous_id.prodMk continuous_const)))
      have h6 : ∀ᶠ y in 𝓝 a, y ∈ F.W := F.hWo.mem_nhds F.hcW
      exact h6.and ((h5.tendsto a).eventually (GG.mem_piece_eventually F.hcW one_pos (F.ret (h i + 1))))
    obtain ⟨O, hOsub, hOo, haO⟩ := _root_.mem_nhds_iff.1 hO
    -- a later copy that meets both
    obtain ⟨j, ⟨⟨y₁, hy₁K, hy₁V⟩, y₂, hy₂K, hy₂O⟩, hjr⟩ := (((hb _ (hVo.mem_nhds hmem)).and (ha _ (hOo.mem_nhds haO))).and (S.eventually_lt_q F.r)).exists
    obtain ⟨m, hm⟩ := (S.C j).subset_famParaPiece (S.mem j) (S.one_le j) F.hr hjr F.hη F.hτ (ρ := 1) one_pos (0 + t i)
    obtain ⟨z₁, hz₁V, hz₁⟩ := mem_closure_iff.1 (mem_iInter.1 hy₁K m) _ hVo hy₁V
    obtain ⟨z₂, hz₂O, hz₂⟩ := mem_closure_iff.1 (mem_iInter.1 hy₂K m) _ hOo hy₂O
    have h6 := hm m le_rfl F.W GJ F.sysJ F.conv ⟨z₂, hz₂, (hOsub hz₂O).1⟩ z₁ hz₁
    have h7 : {z | z ∈ F.W ∧ (z, z) ∈ famDom (sysGraph F.τ F.η) 1 (0 + t i)} ⊆ {z | z ∈ F.W ∧ (z, z) ∈ famDom (sysGraph F.σ F.θ) 1 (0 + t i)} := fun z hz => ⟨hz.1, hz.2.1, fun h' => hz.2.2 (F.sub z hz.1 h')⟩
    have h8 : z₂ ∈ famParaPiece (sysGraph F.σ F.θ) 1 F.W (0 + t i) z₁ := connectedComponentIn_mono _ h7 (h6 hz₂)
    have hle := (hd i hi).le
    have h9 := rel_const GG one_pos (n := 0 + t i) (e := h i + 1) (k := F.q - 1) (by omega) h8 (by rw [critF_eq_iterate, hqe]; exact (hOsub hz₂O).2)
    have h10 := rel_const GG one_pos (n := 0 + t i) (e := h i + 1) (k := F.q - 1) (by omega) hz₁V h9
    rw [critF_eq_iterate, hqe] at h10
    exact (hd i hi).esc h10
  -- one bound for the energies of all copies near `a`
  have hsep : ∀ i, good i → ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ (∀ w ∈ S.K i, dist w a < s → u w = 1) ∧ (∀ b ∈ S.limit, u b = 0) ∧ ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ≤ E₁ + E₂ := fun i hi => by
    have hK2 : ¬ (S.K i).Subsingleton := fun h => by have := S.big i; rw [diam_subsingleton h] at this; linarith
    -- from the open piece to the copy
    have hext : ∀ u : ℂ → ℝ, Continuous u → (∀ w ∈ (S.C i).para (n i) ∩ MandelbrotSet, dist w a < s → u w = 1) → ∀ w ∈ S.K i, dist w a < s → u w = 1 := fun u hu h1 w hw hws => by
      have h2 := subset_closure_diff (S.C i).isPreconnected hK2 ((S.C i).finite_frontier (n i)) hw
      have h3 : w ∈ closure ((S.K i \ (MandelbrotSet ∩ frontier ((S.C i).para (n i)))) ∩ ball a s) := by
        rw [inter_comm]; exact isOpen_ball.inter_closure ⟨mem_ball.2 hws, h2⟩
      refine closure_minimal (fun z hz => ?_) (isClosed_eq hu continuous_const) h3
      have hzM := S.K_subset i hz.1.1
      refine h1 z ⟨by_contra fun hzP => hz.1.2 ⟨hzM, ?_⟩, hzM⟩ (mem_ball.1 hz.2)
      rw [((S.C i).isOpen_para (n i)).frontier_eq]
      exact ⟨mem_iInter.1 hz.1.1 (n i), hzP⟩
    rcases (hd i hi).count with h1 | h1
    · obtain ⟨u, u1, u2, u3, u4⟩ := hu₁ ⟨i, hi, h1⟩
      exact ⟨u, u1, hext u u1.continuous u2, fun b hb => u3 b (hoff i hi b hb), u4.trans le_self_add⟩
    · obtain ⟨u, u1, u2, u3, u4⟩ := hu₂ ⟨i, hi, h1⟩
      refine ⟨u, u1, hext u u1.continuous u2, fun b hb => u3 b fun hmem => hoff i hi b hb ?_, u4.trans le_add_self⟩
      have h7 : {z | z ∈ F.W ∧ (z, z) ∈ famDom (sysGraph F.τ F.η) 1 (0 + t i)} ⊆ {z | z ∈ F.W ∧ (z, z) ∈ famDom (sysGraph F.σ F.θ) 1 (0 + t i)} := fun z hz => ⟨hz.1, hz.2.1, fun h' => hz.2.2 (F.sub z hz.1 h')⟩
      exact connectedComponentIn_mono _ h7 hmem
  -- an annulus of large modulus
  set E := E₁ + E₂ with hE
  have hEt : E ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hE₁, hE₂⟩
  set b := s / 2 with hb
  have hb0 : 0 < b := by positivity
  set r := b * Real.exp (-(2 * π * (E.toReal + 1))) with hr
  have hr0 : 0 < r := by positivity
  have hrb : r < b := by
    rw [hr]; refine mul_lt_of_lt_one_right hb0 ((Real.exp_lt_exp.2 ?_).trans_eq Real.exp_zero)
    have := Real.pi_pos; have := ENNReal.toReal_nonneg (a := E); nlinarith
  obtain ⟨i, ⟨⟨y, hyK, hyr⟩, h1, h2⟩, h3⟩ := (((ha _ (ball_mem_nhds a hr0)).and ((S.eventually_lt_q F.r).and (S.eventually_lt_q F.p))).and (S.eventually_lt_q F.q)).exists
  have hyr : dist y a < r := hyr
  obtain ⟨u, u1, u2, u3, u4⟩ := hsep i ⟨h1, h2, h3, y, hyK, mem_ball.2 (by linarith)⟩
  obtain ⟨y', hy'K, hy'⟩ := hfar i b (by linarith)
  obtain ⟨z, hzA, hz⟩ : ∃ z ∈ S.limit, b ≤ dist z a := by
    by_contra hcon
    push Not at hcon
    have h4 : diam S.limit ≤ 2 * b := diam_le_of_subset_closedBall hb0.le fun y hy => mem_closedBall.2 (hcon y hy).le
    linarith [S.le_diam_limit]
  have h4 := log_le_energy u1 hr0 hrb (c := a)
    (fun ρ hρ => by
      obtain ⟨w, hw, e⟩ := (S.C i).isPreconnected.intermediate_value hyK hy'K (f := fun z => dist z a) (by fun_prop) (show ρ ∈ Icc (dist y a) (dist y' a) from ⟨by linarith [hρ.1], by linarith [hρ.2]⟩)
      have e : dist w a = ρ := e
      exact ⟨w, e, u2 w hw (by rw [e]; linarith [hρ.2])⟩)
    fun ρ hρ => by
      obtain ⟨w, hw, e⟩ := S.isPreconnected_limit.intermediate_value ha hzA (f := fun z => dist z a) (by fun_prop) (show ρ ∈ Icc (dist a a) (dist z a) from ⟨by rw [dist_self]; linarith [hρ.1], by linarith [hρ.2]⟩)
      exact ⟨w, e, u3 w hw⟩
  have h5 : Real.log (b / r) / (2 * π) = E.toReal + 1 := by
    have e : b / r = Real.exp (2 * π * (E.toReal + 1)) := by rw [hr, Real.exp_neg]; field_simp
    rw [e, Real.log_exp]; have := Real.pi_pos; field_simp
  rw [h5] at h4
  have h6 := ENNReal.toReal_mono hEt (h4.trans u4)
  rw [ENNReal.toReal_ofReal (by have := ENNReal.toReal_nonneg (a := E); linarith)] at h6
  linarith

/-- **Copies with a large gap in the periods are small.** -/
theorem small_of_gap (D : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ Q, ∀ c ∈ MandelbrotSet, ∀ q ≥ Q, ∀ C : RayCopy c q, (∀ q', PuzzlePeriod c q' → q' ≤ D ∨ q ≤ q') → diam C.carrier < δ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨S⟩ := exists_gapSeq (D := D) (δ := δ) hcon
  exact false_of_gapSeq hδ S

/-- **The prime copies of large period are small**, primitive or satellite. -/
theorem small_of_prime {δ : ℝ} (hδ : 0 < δ) : ∃ Q, ∀ c ∈ MandelbrotSet, ∀ q ≥ Q, ∀ C : RayCopy c q, (∀ q', 1 < q' → PuzzlePeriod c q' → q ≤ q') → diam C.carrier < δ := by
  obtain ⟨Q, hQ⟩ := small_of_gap 1 hδ
  exact ⟨Q, fun c hc q hq C h => hQ c hc q hq C fun q' hq' => (Nat.lt_or_ge 1 q').symm.imp id fun h1 => h q' h1 hq'⟩

/-- **Local connectivity at the parameters with fast levels**: there is a function `Q` such that `M` is locally connected at `c`, if for every `k` there are puzzle periods `p < q` of `c` with no puzzle period between them and `Q p k ≤ q`. -/
theorem locallyConnectedAt_of_fast : ∃ Q : ℕ → ℕ → ℕ, ∀ (c : ℂ) (hc : c ∈ MandelbrotSet), (∀ k, ∃ p q, p < q ∧ Q p k ≤ q ∧ PuzzlePeriod c q ∧ ∀ q', PuzzlePeriod c q' → q' ≤ p ∨ q ≤ q') → Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩ := by
  choose Q hQ using fun p k : ℕ => small_of_gap p (δ := 1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  refine ⟨Q, fun c hc h U hU => ?_⟩
  obtain ⟨O, hO, hOU⟩ := (mem_nhds_subtype _ _ _).1 hU
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨p, q, -, hq, hqP, hgap⟩ := h k
  obtain ⟨C⟩ := exists_rayCopy hc hqP
  have h1 := (hQ p k c hc q hq C hgap).trans hk
  have hsub : C.carrier ⊆ ball c ε := fun x hx => mem_ball.2 ((dist_le_diam_of_mem C.isCompact.isBounded hx C.self_mem).trans_lt h1)
  obtain ⟨X, hXM, -, hXc, hXε, V, hV, hcV, hVX⟩ := C.exists_nhd hc hsub
  refine ⟨Subtype.val ⁻¹' X, mem_of_superset ((hV.preimage continuous_subtype_val).mem_nhds hcV) fun x hx => hVX ⟨hx, x.2⟩, ?_, fun x hx => hOU (hεO (hXε hx))⟩
  refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 hXM]

end

end MLC.Necklace
