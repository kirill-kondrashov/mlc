import Mlc.Research.GoodParameters

/-!
# Lemma T at branch points of the `1/3`-limb

Let `c ∈ M` be inside the pair `C_0 = (9/56, 15/56)`, and let its critical value fall on the fixed point `α` of the rays `1/7`, `2/7`, `4/7`.
Three parameter rays land at `c` (`exists_three_rays`).

* `trivialFibre_alpha`: the pairs `A_l`, `B_l`, `C_l` of the star at `α` (`StarData`) are cells in every neighbourhood of `α`. They fall on
  `α` itself, and they are not precritical, since `c` is inside `C_0`.
* **`goodParam_of_falls`**: so `c` is a good parameter, and Lemma T holds there.
* **`exists_branch_point`**: near the landing point of every dyadic parameter ray in `(9/56, 15/56)` there are such parameters `c`: three
  parameter rays land at `c`, and Lemma T holds at `c`. These are the first points of `∂M` with several rays for which Lemma T is proved.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c α : ℂ}

/-- The pairs of the star as pairs of a cell. -/
def starC (l : ℕ) : PairData := ⟨1 / 7, 1 / 7 + starE l, 2 / 7 - starE l, 2 / 7, 3 * l + 3, 0⟩
def starB (l : ℕ) : PairData := ⟨2 / 7, 2 / 7 + 2 * starE l, 4 / 7 - 2 * starE l, 4 / 7, 3 * l + 2, 0⟩
def starA (l : ℕ) : PairData := ⟨4 / 7, 4 / 7 + 4 * starE l, 8 / 7 - 4 * starE l, 8 / 7, 3 * l + 1, 0⟩

lemma marked_alpha (hc : c ∈ MandelbrotSet) (hα : SeventhsAt c α) : Marked c 3 1 (fun _ => 1 / 7) :=
  ⟨by norm_num, hc, fun _ _ => ⟨1, by norm_num⟩, fun _ _ => by rw [Lands.lp_eq hα.land₁]; exact hα.repelling₃⟩

/-- **The star is a cell in every neighbourhood of `α`.** -/
theorem trivialFibre_alpha (hc : c ∈ MandelbrotSet) (hα : SeventhsAt c α) (hS : SideIn (1 / 7) (2 / 7) (1 / 7) (2 / 7) c)
    (hC : SideIn (9 / 56) (15 / 56) (9 / 56) (15 / 56) c) : TrivialFibre c 3 1 (fun _ => 1 / 7) 0 := by
  classical
  intro ε hε
  have hψ := isInvBottcher_psiU hc
  obtain ⟨u, v, w, D⟩ := star_land_of_sideIn hc hα hS hC
  simp only [Lands.lp_eq hα.land₁]
  have a₁ := fun l => tendsto_dynRay_of_extRay (D.a₁ l)
  have a₂ := fun l => tendsto_dynRay_of_extRay (D.a₂ l)
  have b₁ := fun l => tendsto_dynRay_of_extRay (D.b₁ l)
  have b₂ := fun l => tendsto_dynRay_of_extRay (D.b₂ l)
  have c₁ := fun l => tendsto_dynRay_of_extRay (D.c₁ l)
  have c₂ := fun l => tendsto_dynRay_of_extRay (D.c₂ l)
  have l₈ : Lands c (8 / 7) α := tendsto_dynRay_add_int 1 (by norm_num) hα.land₁
  have hE := starE_pos
  have hE' := starE_le
  -- the critical value is none of the landing points
  obtain ⟨w', hw₁, hw₂, hcs⟩ := sideIn_iff_ptSide.1 hC
  have hout : ∀ φ : ℝ, Lands c φ c → ∃ m : ℤ, 9 / 56 < φ + m ∧ φ + m < 15 / 56 := fun φ hφ =>
    PtSide.angle hc (by norm_num) (by norm_num) (tendsto_dynRay_of_extRay hw₁) (tendsto_dynRay_of_extRay hw₂) hcs hφ
  have hno : ∀ φ : ℝ, 15 / 56 ≤ φ → φ ≤ 9 / 56 + 1 → ¬ Lands c φ c := by
    intro φ h1 h2 h
    obtain ⟨m, m1, m2⟩ := hout φ h
    have q1 : (m : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
    have q2 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith
    have := Int.cast_lt.1 q1
    have := Int.cast_lt.1 q2
    omega
  have hzero : ∀ {x y : ℂ}, fc c x = y → y ≠ c → x ≠ 0 := by
    rintro x y h h' rfl
    exact h' (by rw [← h, fc_zero_eq])
  have hwc : ∀ l, w l ≠ c := fun l e => hno (2 / 7 - starE l) (by linarith [hE' l]) (by linarith [hE l]) (by
    have h := c₂ l; rw [e] at h; exact h)
  have hvc : ∀ l, v l ≠ c := fun l e => hno (2 / 7 + 2 * starE l) (by linarith [hE l]) (by linarith [hE' l]) (by
    have h := b₁ l; rw [e] at h; exact h)
  have huc : ∀ l, u l ≠ c := fun l e => hno (4 / 7 + 4 * starE l) (by linarith [hE l]) (by linarith [hE' l]) (by
    have h := a₁ l; rw [e] at h; exact h)
  have hu0 : ∀ l, u l ≠ 0 := fun l => by
    cases l with
    | zero => rw [D.u_zero]; exact neg_ne_zero.2 hα.ne_zero
    | succ l => exact hzero (D.fc_u l) (hwc l)
  have hw0 : ∀ l, w l ≠ 0 := fun l => hzero (D.fc_w l) (hvc l)
  have hv0 : ∀ l, v l ≠ 0 := fun l => hzero (D.fc_v l) (huc l)
  have step : ∀ {x y : ℂ} {n : ℕ}, x ≠ 0 → fc c x = y → (∀ j < n, (fc c)^[j] y ≠ 0) → ∀ j < n + 1, (fc c)^[j] x ≠ 0 := by
    intro x y n h1 h2 h3 j hj
    cases j with
    | zero => exact h1
    | succ j => rw [Function.iterate_succ_apply, h2]; exact h3 j (by omega)
  have nu : ∀ l, ∀ j < 3 * l + 1, (fc c)^[j] (u l) ≠ 0 := by
    intro l
    induction l with
    | zero => intro j hj; obtain rfl : j = 0 := by omega
              exact hu0 0
    | succ l ih => exact step (hu0 _) (D.fc_u l) (step (hw0 l) (D.fc_w l) (step (hv0 l) (D.fc_v l) ih))
  have nv : ∀ l, ∀ j < 3 * l + 2, (fc c)^[j] (v l) ≠ 0 := fun l => step (hv0 l) (D.fc_v l) (nu l)
  have nw : ∀ l, ∀ j < 3 * l + 3, (fc c)^[j] (w l) ≠ 0 := fun l => step (hw0 l) (D.fc_w l) (nv l)
  have hder : ∀ {x : ℂ} {n : ℕ}, (∀ j < n, (fc c)^[j] x ≠ 0) → deriv ((fc c)^[n]) x ≠ 0 := fun h h0 => by
    obtain ⟨j, hj, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 h0
    exact h j hj h0
  -- the regions decrease to `α`
  set X : ℕ → Set ℂ := fun l => {x | x ∈ K c ∧ ¬ InA (psiU c) u l x ∧ ¬ InB (psiU c) v l x ∧ ¬ InC (psiU c) w l x} with hX
  have hXc : ∀ l, IsCompact (X l) := fun l => by
    obtain ⟨o1, o2, o3⟩ := D.isOpen_in l
    have : X l = K c \ ({x | InA (psiU c) u l x} ∪ {x | InB (psiU c) v l x} ∪ {x | InC (psiU c) w l x}) := by
      ext x; simp only [hX, mem_ofPred_eq, Set.mem_sdiff, mem_union, not_or, and_assoc]
    rw [this]
    exact (filled_julia_set_compact c).diff ((o1.union o2).union o3)
  have hanti : Antitone X := antitone_nat_of_succ_le fun l x hx => by
    have e := starE_succ l
    have h0 := hE l
    have h1 := hE' l
    obtain ⟨g0, g1, g2, g3⟩ := hx
    refine ⟨g0, fun h => g1 ?_, fun h => g2 ?_, fun h => g3 ?_⟩
    · exact PtSide.mono hψ hc (by rw [e]; linarith) (by rw [e]; linarith) (by rw [e]; linarith) (D.a₁ l) (D.a₂ l) (D.a₂ (l + 1)) h
    · exact PtSide.mono hψ hc (by rw [e]; linarith) (by rw [e]; linarith) (by rw [e]; linarith) (D.b₁ l) (D.b₂ l) (D.b₂ (l + 1)) h
    · exact PtSide.mono hψ hc (by rw [e]; linarith) (by rw [e]; linarith) (by rw [e]; linarith) (D.c₁ l) (D.c₂ l) (D.c₂ (l + 1)) h
  obtain ⟨l, hl⟩ := exists_subset_nhds_of_isCompact (directed_of_isDirected_le fun _ _ h => hanti h) hXc
    (U := ball α ε) (isOpen_ball.mem_nhdsSet.2 fun x hx => by
      rw [mem_iInter] at hx
      have : x = α := D.eq_of_star hα.repelling ⟨(hx 0).1, fun k => ⟨(hx k).2.1, (hx k).2.2.1, (hx k).2.2.2⟩⟩
      rw [this]; exact mem_ball_self hε)
  have h0 := hE l
  have h1 := hE' l
  have pA : lp c (starA l).A = u l := Lands.lp_eq (a₁ l)
  have pB : lp c (starB l).A = v l := Lands.lp_eq (b₁ l)
  have pC : lp c (starC l).A = w l := Lands.lp_eq (c₁ l)
  obtain ⟨fA₁, fA₂⟩ := falls_star l
  obtain ⟨fB₁, fB₂⟩ := falls_B l
  have fC₁ : Falls (1 / 2) (3 * l + 2) (1 / 7 + starE l) := fB₁.half 0 (by push_cast; ring)
  have fC₂ : Falls (1 / 2) (3 * l + 2) (2 / 7 - starE l) := fB₂.half 0 (by push_cast; ring)
  have it : ∀ {x : ℝ} {y : ℂ} {N : ℕ}, Falls (1 / 2) N x → Lands c x y → (fc c)^[N + 1] y = α := fun hf hl =>
    tendsto_nhds_unique (Lands.iterate hc hl _) (hf.of_half.tendsto hα)
  have p7 : ∃ m : ℤ, (2 : ℝ) ^ 3 * (1 / 7) = 1 / 7 + m := ⟨1, by norm_num⟩
  have p27 : ∃ m : ℤ, (2 : ℝ) ^ 3 * (2 / 7) = 2 / 7 + m := ⟨2, by norm_num⟩
  have p47 : ∃ m : ℤ, (2 : ℝ) ^ 3 * (4 / 7) = 4 / 7 + m := ⟨4, by norm_num⟩
  have p87 : ∃ m : ℤ, (2 : ℝ) ^ 3 * (8 / 7) = 8 / 7 + m := ⟨8, by norm_num⟩
  have all : ∀ {P : PairData → Prop}, P (starA l) → P (starB l) → P (starC l) →
      ∀ d ∈ ({starA l, starB l, starC l} : Finset PairData), P d := by
    intro P h1 h2 h3 d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  refine ⟨{starA l, starB l, starC l}, ⟨⟨starA l, by simp⟩, all ?_ ?_ ?_, ?_, all hα.land₄ hα.land₂ hα.land₁, all l₈ hα.land₄ hα.land₂,
    all ?_ ?_ ?_, all ?_ ?_ ?_, all ?_ ?_ ?_⟩, fun x hx => hl ?_⟩
  · exact ⟨by simp only [starA]; linarith, by simp only [starA]; linarith, by simp only [starA]; linarith,
      by simp only [starA]; norm_num, p47, p87, fA₁.of_half.period, fA₂.of_half.period⟩
  · exact ⟨by simp only [starB]; linarith, by simp only [starB]; linarith, by simp only [starB]; linarith,
      by simp only [starB]; norm_num, p27, p47, fB₁.of_half.period, fB₂.of_half.period⟩
  · exact ⟨by simp only [starC]; linarith, by simp only [starC]; linarith, by simp only [starC]; linarith,
      by simp only [starC]; norm_num, p7, p27, fC₁.of_half.period, fC₂.of_half.period⟩
  · -- the three sectors are disjoint
    have key : ∀ {x y x' y' : ℝ} {m : ℤ} (i j : ℤ), x + m < y' → x' < y + m → y' - x ≤ i → (j : ℝ) ≤ x' - y → j < m ∧ m < i := by
      intro x y x' y' m i j h1 h2 h3 h4
      exact ⟨(Int.cast_lt (R := ℝ)).1 (by linarith), (Int.cast_lt (R := ℝ)).1 (by linarith)⟩
    refine all (all ?_ ?_ ?_) (all ?_ ?_ ?_) (all ?_ ?_ ?_) <;> intro m m1 m2 <;> simp only [starA, starB, starC] at m1 m2
    · obtain ⟨q1, q2⟩ := key 1 (-1) m1 m2 (by push_cast; norm_num) (by push_cast; norm_num)
      exact ⟨rfl, by omega⟩
    · obtain ⟨q1, q2⟩ := key 0 (-1) m1 m2 (by push_cast; norm_num) (by push_cast; norm_num); omega
    · obtain ⟨q1, q2⟩ := key 0 (-1) m1 m2 (by push_cast; norm_num) (by push_cast; norm_num); omega
    · obtain ⟨q1, q2⟩ := key 1 0 m1 m2 (by push_cast; norm_num) (by push_cast; norm_num); omega
    · obtain ⟨q1, q2⟩ := key 1 (-1) m1 m2 (by push_cast; norm_num) (by push_cast; norm_num)
      exact ⟨rfl, by omega⟩
    · obtain ⟨q1, q2⟩ := key 0 (-1) m1 m2 (by push_cast; norm_num) (by push_cast; norm_num); omega
    · obtain ⟨q1, q2⟩ := key 1 0 m1 m2 (by push_cast; norm_num) (by push_cast; norm_num); omega
    · obtain ⟨q1, q2⟩ := key 1 0 m1 m2 (by push_cast; norm_num) (by push_cast; norm_num); omega
    · obtain ⟨q1, q2⟩ := key 1 (-1) m1 m2 (by push_cast; norm_num) (by push_cast; norm_num)
      exact ⟨rfl, by omega⟩
  · rw [pA]; exact ⟨a₁ l, a₂ l⟩
  · rw [pB]; exact ⟨b₁ l, b₂ l⟩
  · rw [pC]; exact ⟨c₁ l, c₂ l⟩
  · rw [pA]; exact D.u_ne l
  · rw [pB]; exact D.v_ne l
  · rw [pC]; exact D.w_ne l
  · rw [pA]; exact ⟨one_pos, it fA₁ (a₁ l), hder (nu l)⟩
  · rw [pB]; exact ⟨one_pos, it fB₁ (b₁ l), hder (nv l)⟩
  · rw [pC]; exact ⟨one_pos, it fC₁ (c₁ l), hder (nw l)⟩
  · obtain ⟨g0, g⟩ := mem_regionK.1 hx
    refine ⟨g0, fun h => g (starA l) (by simp) ?_, fun h => g (starB l) (by simp) ?_, fun h => g (starC l) (by simp) ?_⟩
    · rw [pA]; exact h
    · rw [pB]; exact h
    · rw [pC]; exact h

/-- **A parameter inside `C_0` whose critical value falls on `α` is good.** -/
theorem goodParam_of_falls (hc : c ∈ MandelbrotSet) (hα : SeventhsAt c α) (hS : SideIn (1 / 7) (2 / 7) (1 / 7) (2 / 7) c)
    (hC : SideIn (9 / 56) (15 / 56) (9 / 56) (15 / 56) c) {k : ℕ} (hk : (fc c)^[k] c = α) : GoodParam c := by
  refine ⟨3, 1, fun _ => 1 / 7, marked_alpha hc hα, fun i hi => ?_, k, 0, one_pos, by rw [Lands.lp_eq hα.land₁]; exact hk⟩
  obtain rfl : i = 0 := by omega
  exact trivialFibre_alpha hc hα hS hC

/-- **Three parameter rays land at `c`** if the critical value falls on `α`; their angles are different modulo `1`. -/
theorem exists_three_rays (hc : c ∈ MandelbrotSet) (hα : SeventhsAt c α) {k : ℕ} (hk : (fc c)^[k] c = α) :
    ∃ θ₁ θ₂ θ₃ : ℝ, Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 c) ∧ Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 c) ∧ Tendsto (paraRay θ₃) (𝓝[>] 1) (𝓝 c) ∧
      (∀ m : ℤ, θ₁ ≠ θ₂ + m) ∧ (∀ m : ℤ, θ₁ ≠ θ₃ + m) ∧ ∀ m : ℤ, θ₂ ≠ θ₃ + m := by
  have hfix : (fc c)^[3] α = α := Function.iterate_fixed hα.fixed 3
  have hd0 : deriv ((fc c)^[k]) c ≠ 0 := fun h0 => by
    obtain ⟨j, -, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c c _).1 h0
    exact iterate_ne_zero_of_repelling (by norm_num) hfix hk hα.repelling₃ j h0
  have key : ∀ {φ : ℝ}, (∃ m : ℤ, (2 : ℝ) ^ 3 * φ = φ + m) → Lands c φ α →
      ∃ θ : ℝ, (∃ i : ℤ, (2 : ℝ) ^ k * θ = φ + i) ∧ Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c) := by
    intro φ hφ hl
    obtain ⟨θ, hi, hθ⟩ := exists_lift hc (by norm_num : 1 ≤ 3) k (w := c) hφ (by rw [hk]; exact hl)
    obtain ⟨m, hm⟩ := per_of_shift hφ hi
    exact ⟨θ, hi, paraRay_lands_of_dynRay_lands hc (by norm_num) hm hθ (by rw [hk]; exact hα.repelling₃) hd0⟩
  obtain ⟨θ₁, ⟨i₁, h₁⟩, t₁⟩ := key ⟨1, by norm_num⟩ hα.land₁
  obtain ⟨θ₂, ⟨i₂, h₂⟩, t₂⟩ := key ⟨2, by norm_num⟩ hα.land₂
  obtain ⟨θ₃, ⟨i₃, h₃⟩, t₃⟩ := key ⟨4, by norm_num⟩ hα.land₄
  have ne : ∀ {x y : ℝ} {φ ψ : ℝ} {i j : ℤ} (t : ℤ), (2 : ℝ) ^ k * x = φ + i → (2 : ℝ) ^ k * y = ψ + j → 7 * (φ - ψ) = t →
      ¬ (7 ∣ t) → ∀ m : ℤ, x ≠ y + m := by
    rintro x y φ ψ i j t hx hy ht hdvd m rfl
    refine hdvd ⟨2 ^ k * m + j - i, ?_⟩
    have : (t : ℝ) = ((7 * (2 ^ k * m + j - i) : ℤ) : ℝ) := by
      rw [← ht]; push_cast; rw [mul_add, hy] at hx; linear_combination -7 * hx
    exact_mod_cast this
  exact ⟨θ₁, θ₂, θ₃, t₁, t₂, t₃, ne (-1) h₁ h₂ (by push_cast; norm_num) (by norm_num),
    ne (-3) h₁ h₃ (by push_cast; norm_num) (by norm_num), ne (-2) h₂ h₃ (by push_cast; norm_num) (by norm_num)⟩

/-- **Lemma T at points with three rays.** Let `θ₀ = t/2^k` be a dyadic angle in `(9/56, 15/56)` and `c₀` the landing point of the
parameter ray `θ₀`. In every neighbourhood of `c₀` there is a parameter `y ∈ ∂M`, `y ≠ c₀`, at which three parameter rays land, and every return
budget has a realization in the parameter plane at `y`. -/
theorem exists_branch_point {θ₀ : ℝ} {k : ℕ} {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = t) (h1 : 9 / 56 < θ₀) (h2 : θ₀ < 15 / 56) :
    ∃ c₀ : ℂ, Tendsto (paraRay θ₀) (𝓝[>] 1) (𝓝 c₀) ∧ ∀ ε > 0, ∃ y ∈ frontier MandelbrotSet, y ≠ c₀ ∧ ‖y - c₀‖ < ε ∧
      (∃ θ₁ θ₂ θ₃ : ℝ, Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 y) ∧ Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 y) ∧
        Tendsto (paraRay θ₃) (𝓝[>] 1) (𝓝 y) ∧ (∀ m : ℤ, θ₁ ≠ θ₂ + m) ∧ (∀ m : ℤ, θ₁ ≠ θ₃ + m) ∧ ∀ m : ℤ, θ₂ ≠ θ₃ + m) ∧
      ∀ B : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet y B) := by
  obtain ⟨r₀, hr, l₁, l₂⟩ := sevenths_land_together
  obtain ⟨x₁, m₁, m₂, hsub, hside⟩ := exists_wake_C0 hr l₁ l₂
  have B := nestBase_dyadic hr l₁ l₂ (by norm_num) (by norm_num) m₁ m₂ hsub ht h1 h2
  obtain ⟨J, y, H⟩ := B.exists_nest
  obtain ⟨c₀, hc₀⟩ := exists_paraRay_landing_of_per le_rfl B.per
  have hne : c₀ ≠ x₁ := fun e => ne_x1_of_dyadic hr l₁ l₂ m₁ ht (e ▸ hc₀)
  refine ⟨c₀, hc₀, fun ε hε => ?_⟩
  -- a level `j ≥ 3` whose root is close to `c₀` and different from `x₁`
  obtain ⟨j₀, hj₀, hball⟩ := H.shrink hc₀ hne (lt_min hε (dist_pos.2 hne.symm))
  set j := j₀ + 3 with hj
  have hjJ : J ≤ j := by omega
  have hsubW : ∀ i, RayNest.W θ₀ (3 / 14) (1 / 14) k 1 y (j₀ + i) ⊆ RayNest.W θ₀ (3 / 14) (1 / 14) k 1 y j₀ := fun i => by
    induction i with
    | zero => exact Subset.rfl
    | succ i ih => exact (H.W_succ_subset (show J ≤ j₀ + i by omega)).trans ih
  obtain ⟨s1, s2, s3⟩ := H.mem_sector j
  have hyM := mem_mandelbrot_of_tendsto (H.ray₁ j hjJ)
  have hyb : y j ∈ ball c₀ (min ε (dist x₁ c₀)) := hball ⟨hyM,
    closure_mono (hsubW 3) (root_mem_closure_wake (H.ray₁ j hjJ) (by linarith) s3)⟩
  have hyx : y j ≠ x₁ := by
    intro e
    rw [e, mem_ball] at hyb
    exact lt_irrefl _ (hyb.trans_le (min_le_right _ _))
  have hy0 : y j ≠ c₀ := fun e => by
    have h := H.mem_W hc₀ hne hjJ
    rw [← e] at h
    exact wake_subset_compl h (Or.inl rfl)
  have hyΩ : y j ∈ wake (9 / 56) (15 / 56) x₁ :=
    mem_wake_of_tendsto m₁ m₂ (by norm_num) (by norm_num) ⟨H.in₁ j hjJ, by linarith [H.in₂ j hjJ]⟩ (H.ray₁ j hjJ) hyx
  obtain ⟨⟨α, hα⟩, hS⟩ := sideIn_sevenths_of_mem_wake hr l₁ l₂ hyM (hsub hyΩ)
  -- the critical value falls on `-α` after `k + j` steps
  have A := H.angles j
  obtain ⟨m, hm⟩ := A.per₁
  have hneg : Lands (y j) (2 ^ (k + 1 * j) * nestAngle θ₀ k 1 (-(3 / 14)) j) (-α) := by
    obtain ⟨m', hm'⟩ := nestAngle_shift H.per j
    have hm' := hm' (-(3 / 14)) 0
    simp only [add_zero, mul_zero, pow_zero, div_one] at hm'
    refine tendsto_dynRay_add_int (t - 1 + m') ?_ (Lands.neg hyM hα.land₂ 0)
    rw [hm', ht]; push_cast; ring
  have hαl : Lands (y j) (2 ^ (k + 1 * j + 1) * nestAngle θ₀ k 1 (-(3 / 14)) j) α := by
    have := tendsto_dynRay_double hyM hneg
    rwa [fc_neg, hα.fixed, ← mul_assoc, ← pow_succ'] at this
  have hd := dynRay_lands_at_paraRay_landing (k := k + 1 * j + 1) (p := 3) (m := m) (by norm_num)
    (by rw [pow_add, mul_right_comm, mul_comm, hm]) (H.ray₁ j hjJ) hαl hα.repelling₃
  have e₁ : (fc (y j))^[k + 1 * j] (y j) = -α := tendsto_nhds_unique (Lands.iterate hyM hd _) hneg
  have e₂ : (fc (y j))^[k + 1 * j + 1] (y j) = α := tendsto_nhds_unique (Lands.iterate hyM hd _) hαl
  have hyT : y j ∉ tailP 3 3 := by
    rintro ⟨i, hi, hper⟩
    have h3 : (fc (y j))^[k + 1 * j + 3] (y j) = (fc (y j))^[k + 1 * j] (y j) := by
      obtain ⟨q, hq⟩ : ∃ q, k + 1 * j = q + i := ⟨k + 1 * j - i, by omega⟩
      rw [hq, show q + i + 3 = q + (i + 3) by ring, Function.iterate_add_apply _ q, hper, ← Function.iterate_add_apply]
    rw [show k + 1 * j + 3 = 2 + (k + 1 * j + 1) by ring, Function.iterate_add_apply, e₂, Function.iterate_fixed hα.fixed, e₁] at h3
    exact hα.ne_zero (self_eq_neg.1 h3)
  have hC := hside _ hyM hyΩ hyT
  refine ⟨y j, mem_frontier_of_tendsto (H.ray₁ j hjJ), hy0, ?_, exists_three_rays hyM hα e₂,
    fun b => (goodParam_of_falls hyM hα hS hC e₂).nonempty_parameterRealization b⟩
  rw [← dist_eq_norm]
  exact (mem_ball.1 hyb).trans_le (min_le_left _ _)

end

end MLC.Quadratic
