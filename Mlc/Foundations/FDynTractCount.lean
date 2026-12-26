import Mlc.Foundations.FDynTract

/-!
# Recurrence of the components at an attracting point of an inverse branch

Let `D = B(z, R)`, `U` open, `G ≥ 0` continuous, zero off `U`, `Φ` holomorphic on `U` with `|Φ| = e^G`. Let `g : D → D` contract to `z` and
`G ∘ g = λ G`. For `w ∈ D ∩ U` **two of the points `g^n(w)` are in one component of `D ∩ U`** (`exists_same_component`).

Proof. Suppose that the components `W_n` of the points are different, hence disjoint. By the tract inequality on the balls of radius `R/2^{j+2}`,
`G ≤ C ∏_{j<L} a_n(j)` on `W_n ∩ B(z, R/2^{L+1})`, and `∑_n a_n(j) ≤ 4`. For `N` of the `n` the product of all `a_n(j)`, `j < L`, is at most
`(4/N)^{NL}`; but `G(g^n(w))` decreases only as `λ^{aL}`, with `a` independent of `N`. This is a contradiction if `λ^a N > 4`.
This is a count of the Denjoy–Carleman–Ahlfors type.
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-- If `∑ a_n ≤ 4` over `N` indices, then `∏ (N/4) a_n ≤ 1`. -/
lemma prod_le_one_of_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i) (h : ∑ i ∈ s, a i ≤ 4) :
    ∏ i ∈ s, ((s.card : ℝ) / 4 * a i) ≤ 1 := by
  calc ∏ i ∈ s, ((s.card : ℝ) / 4 * a i) ≤ ∏ i ∈ s, Real.exp ((s.card : ℝ) / 4 * a i - 1) :=
        Finset.prod_le_prod₀ (fun i hi => mul_nonneg (by positivity) (h0 i hi)) fun i _ => by
          have := Real.add_one_le_exp ((s.card : ℝ) / 4 * a i - 1); linarith
    _ = Real.exp ((s.card : ℝ) / 4 * ∑ i ∈ s, a i - s.card) := by
        rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
    _ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [(Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card)])

/-- A frontier point of a component of an open set is not in the set. -/
lemma mem_connectedComponentIn_of_mem_closure {V : Set ℂ} (hV : IsOpen V) {w y : ℂ} (hy : y ∈ closure (connectedComponentIn V w)) (hyV : y ∈ V) :
    y ∈ connectedComponentIn V w := by
  obtain ⟨u, h1, h2⟩ := mem_closure_iff.1 hy _ hV.connectedComponentIn (mem_connectedComponentIn hyV)
  rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq h1]
  exact mem_connectedComponentIn hyV

/-- The scales. -/
def scale (R : ℝ) (j : ℕ) : ℝ := R / 2 / 2 ^ j

lemma scale_pos {R : ℝ} (hR : 0 < R) (j : ℕ) : 0 < scale R j := by unfold scale; positivity

lemma scale_succ (R : ℝ) (j : ℕ) : 2 * scale R (j + 1) = scale R j := by unfold scale; rw [pow_succ]; field_simp

lemma scale_le {R : ℝ} (hR : 0 < R) (j : ℕ) : scale R j ≤ R / 2 := div_le_self (by positivity) (one_le_pow₀ (by norm_num))

/-- The share of `W` at the scale `j`. -/
def share (W : Set ℂ) (z : ℂ) (R : ℝ) (j : ℕ) : ℝ := volume.real (W ∩ closedBall z (scale R j)) / (π * scale R (j + 1) ^ 2)

lemma share_nonneg (W : Set ℂ) (z : ℂ) (R : ℝ) (j : ℕ) : 0 ≤ share W z R j := by unfold share; positivity

/-- The shares of disjoint sets have the sum at most `4`. -/
lemma sum_share_le {ι : Type*} (s : Finset ι) (W : ι → Set ℂ) (hW : ∀ i, IsOpen (W i)) (hd : (s : Set ι).PairwiseDisjoint W)
    (z : ℂ) {R : ℝ} (hR : 0 < R) (j : ℕ) : ∑ i ∈ s, share (W i) z R j ≤ 4 := by
  have hp := scale_pos hR (j + 1)
  have hq := scale_pos hR j
  unfold share
  rw [← Finset.sum_div, div_le_iff₀ (by positivity), ← measureReal_biUnion_finset
    (fun a ha b hb hab => (hd ha hb hab).mono inter_subset_left inter_subset_left)
    (fun i _ => (hW i).measurableSet.inter measurableSet_closedBall)
    (fun i _ => ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne)]
  have h5 : volume.real (closedBall z (scale R j)) = π * scale R j ^ 2 := by
    rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hq.le]; simp; ring
  calc _ ≤ volume.real (closedBall z (scale R j)) := measureReal_mono (iUnion₂_subset fun i _ => inter_subset_right) measure_closedBall_lt_top.ne
    _ = _ := by rw [h5, ← scale_succ]; ring

/-- The tract inequality over `L` scales. -/
theorem le_prod_share {Φ : ℂ → ℂ} {G : ℂ → ℝ} {U : Set ℂ} {z : ℂ} {R C : ℝ} (hR : 0 < R) (hU : IsOpen U) (hG : Continuous G)
    (h0 : ∀ y, 0 ≤ G y) (hG0 : ∀ y, y ∉ U → G y = 0) (hΦ : DifferentiableOn ℂ Φ U) (hlog : ∀ y ∈ U, ‖Φ y‖ = Real.exp (G y))
    (hC : ∀ y ∈ closedBall z (R / 2), G y ≤ C) (w : ℂ) (L : ℕ) :
    ∀ y ∈ connectedComponentIn (ball z R ∩ U) w, y ∈ closedBall z (scale R L) →
      G y ≤ (∏ j ∈ Finset.range L, share (connectedComponentIn (ball z R ∩ U) w) z R j) * C := by
  set W := connectedComponentIn (ball z R ∩ U) w with hWd
  have hV : IsOpen (ball z R ∩ U) := isOpen_ball.inter hU
  have hWV : W ⊆ ball z R ∩ U := connectedComponentIn_subset _ _
  induction L with
  | zero => intro y _ hy; simpa using hC y (by simpa [scale] using hy)
  | succ L ih =>
    intro y hyW hy
    have hp := scale_pos hR (L + 1)
    have hsub : closedBall y (scale R (L + 1)) ⊆ closedBall z (scale R L) := by
      refine closedBall_subset_closedBall' ?_
      linarith [mem_closedBall.1 hy, scale_succ R L]
    have hsub2 : closedBall z (scale R L) ⊆ ball z R := closedBall_subset_ball (by linarith [scale_le hR L])
    have hS0 : 0 ≤ (∏ j ∈ Finset.range L, share W z R j) * C :=
      mul_nonneg (Finset.prod_nonneg fun j _ => share_nonneg _ _ _ _) ((h0 z).trans (hC z (mem_closedBall_self (by positivity))))
    have h1 := tract_le hp hV.connectedComponentIn hyW hG h0 (hΦ.mono fun u hu => (hWV hu).2) (fun u hu => hlog u (hWV hu).2)
      (fun u h1 h2 h3 => hG0 u fun h4 => h3 (mem_connectedComponentIn_of_mem_closure hV h1 ⟨hsub2 (hsub h2), h4⟩))
      (fun u h1 h2 => ih u h1 (hsub (ball_subset_closedBall h2)))
    refine h1.trans ?_
    rw [Finset.prod_range_succ, mul_comm (∏ j ∈ Finset.range L, share W z R j) (share W z R L), mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hS0
    unfold share
    refine div_le_div_of_nonneg_right (measureReal_mono (inter_subset_inter_right _ (ball_subset_closedBall.trans hsub)) ?_) (by positivity)
    exact ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne

/-- **Recurrence of the components**: two points of the orbit `g^n(w)` are in one component of `B(z, R) ∩ U`. -/
theorem exists_same_component {Φ : ℂ → ℂ} {G : ℂ → ℝ} {U : Set ℂ} {z : ℂ} {R : ℝ} (hR : 0 < R) (hU : IsOpen U) (hG : Continuous G)
    (h0 : ∀ y, 0 ≤ G y) (hG0 : ∀ y, y ∉ U → G y = 0) (hΦ : DifferentiableOn ℂ Φ U) (hlog : ∀ y ∈ U, ‖Φ y‖ = Real.exp (G y))
    {w : ℕ → ℂ} {κ lam : ℝ} (hκ : κ < 1) (hκ0 : 0 ≤ κ) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hwU : ∀ n, w n ∈ ball z R ∩ U)
    (hw : ∀ n, ‖w n - z‖ ≤ κ ^ n * R) (hGw : ∀ n, G (w n) = lam ^ n * G (w 0)) (hpos : 0 < G (w 0)) :
    ∃ i j, i < j ∧ w j ∈ connectedComponentIn (ball z R ∩ U) (w i) := by
  by_contra hcon
  push Not at hcon
  have hV : IsOpen (ball z R ∩ U) := isOpen_ball.inter hU
  set W : ℕ → Set ℂ := fun n => connectedComponentIn (ball z R ∩ U) (w n) with hW
  have hWd : Pairwise fun i j => Disjoint (W i) (W j) := by
    have key : ∀ i j, i < j → Disjoint (W i) (W j) := fun i j hij => by
      rw [Set.disjoint_left]
      intro u h1 h2
      refine hcon i j hij ?_
      rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq h2]
      exact mem_connectedComponentIn (hwU j)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  obtain ⟨C, hC⟩ := (isCompact_closedBall z (R / 2)).bddAbove_image hG.continuousOn
  have hC : ∀ y ∈ closedBall z (R / 2), G y ≤ C := fun y hy => hC (mem_image_of_mem G hy)
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hκ
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / lam ^ a)
  have hla : 0 < lam ^ a := pow_pos hlam a
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNn : N ≠ 0 := by rintro rfl; simp at hN0
  set T : ℝ := lam ^ a * (N / 4) with hT
  have hT1 : 1 < T := by rw [div_lt_iff₀ hla] at hN; rw [hT]; linarith
  -- the bound for every number of scales
  have hbd : ∀ L : ℕ, lam ^ (a + N) * G (w 0) * T ^ L ≤ C := by
    intro L
    set n₀ := a * (L + 1) with hn₀
    set s := Finset.Ico n₀ (n₀ + N) with hs
    have hcard : (s.card : ℝ) = N := by rw [hs, Nat.card_Ico]; simp
    have hlow : ∀ n ∈ s, lam ^ (n₀ + N) * G (w 0) ≤ (∏ j ∈ Finset.range L, share (W n) z R j) * C := by
      intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hn
      have h3 : w n ∈ closedBall z (scale R L) := by
        rw [mem_closedBall, dist_eq_norm]
        refine (hw n).trans ?_
        calc κ ^ n * R ≤ κ ^ n₀ * R := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hκ0 hκ.le h1) hR.le
          _ ≤ (1 / 2) ^ (L + 1) * R := by
            rw [hn₀, pow_mul]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hκ0 a) ha.le _) hR.le
          _ = scale R L := by unfold scale; rw [one_div, inv_pow, pow_succ]; field_simp
      refine le_trans ?_ (le_prod_share hR hU hG h0 hG0 hΦ hlog hC (w n) L (w n) (mem_connectedComponentIn (hwU n)) h3)
      rw [hGw n]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hlam.le hlam1 h2.le) hpos.le
    have hC0 : 0 ≤ C := (h0 z).trans (hC z (mem_closedBall_self (by positivity)))
    have h4 : (lam ^ (n₀ + N) * G (w 0) * (N / 4) ^ L) ^ N ≤ C ^ N := by
      calc (lam ^ (n₀ + N) * G (w 0) * (N / 4) ^ L) ^ N = ∏ _n ∈ s, (lam ^ (n₀ + N) * G (w 0) * (N / 4) ^ L) := by
            rw [Finset.prod_const, hs, Nat.card_Ico]; simp
        _ ≤ ∏ n ∈ s, ((∏ j ∈ Finset.range L, ((N : ℝ) / 4 * share (W n) z R j)) * C) := by
            refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun n hn => ?_
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
            have := mul_le_mul_of_nonneg_right (hlow n hn) (by positivity : (0 : ℝ) ≤ (N / 4) ^ L)
            linarith
        _ = (∏ j ∈ Finset.range L, ∏ n ∈ s, ((s.card : ℝ) / 4 * share (W n) z R j)) * C ^ N := by
            rw [Finset.prod_mul_distrib, Finset.prod_comm, Finset.prod_const, hcard, hs, Nat.card_Ico]; simp
        _ ≤ 1 * C ^ N := by
            refine mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun j _ => Finset.prod_nonneg fun n _ =>
              mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (share_nonneg _ _ _ _)) fun j _ => ?_) (pow_nonneg hC0 N)
            exact prod_le_one_of_sum_le s _ (fun n _ => share_nonneg _ _ _ _)
              (sum_share_le s W (fun n => hV.connectedComponentIn) (fun i _ j _ hij => hWd hij) z hR j)
        _ = C ^ N := one_mul _
    have h5 := (pow_le_pow_iff_left₀ (by positivity) hC0 hNn).1 h4
    refine le_trans (le_of_eq ?_) h5
    rw [hT, mul_pow, hn₀, ← pow_mul, pow_add, pow_add, mul_add, mul_one, pow_add]; ring
  have hlim := (tendsto_pow_atTop_atTop_of_one_lt hT1).const_mul_atTop (show 0 < lam ^ (a + N) * G (w 0) by positivity)
  obtain ⟨L, hL⟩ := (hlim.eventually_gt_atTop C).exists
  exact absurd (hbd L) (not_le.2 hL)

end

end MLC.Quadratic
