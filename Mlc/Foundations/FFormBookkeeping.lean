import Mlc.Research.Wave.WG1PullOff
import Mlc.Research.ExtremalLength
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Bookkeeping lemmas of the routine formalization tasks

* **Pull-off assembly** (R223 (1), G.3.1.4.4.1.5): `pullOffs_of_small_delta`: the pull-off
  alternative for the factors `C_δ = (1 - δ)/δ` for all **small** `δ` (those with `c' C_δ ≥ 2` and
  `c C_δ ≥ C`, i.e. `δ < δ₀`) already gives `PullOffs`.
* **Window counting** (R223 (2), G.3.1.4.4.3.3.5): `card_ge_of_meets_blocks`: a set of positions in
  `[0, N)` that meets every block of `k` consecutive positions has at least `⌊N / k⌋` elements;
  `snakeLair_parallel`: Type-2 rectangles of width `≥ C K` in disjoint regions, at least `λ/(22k)` of
  them, add up in parallel (`extWidth_parallel_finset`) to width `≥ t K` once `λ ≥ 22 k t / C`.
* **Preperiod bound** (R228 (a), D.3.2.3.1): `exists_preperiod_le`: for a self-map of a finite
  collection of `M` members, every member becomes periodic after at most `M - 1 < M` steps.
* **Proportional splitting** (R230 (a), D.2.3.A2.3.1.1.2–3): `proportional_split`: if
  `∑ T_i ≤ X + B` for nonnegative weights on a finite set of arcs, then `T_i = X_i + B_i` with
  `∑ X_i ≤ X`, `∑ B_i ≤ B` (and hence `∑_i ‖B_i‖₁ ≤ ‖B‖₁`).
* **The chart dictionary** (R232 (c), T.2.2.1.4.3): `chart_injective_iff`: the chart `ξ` with
  `F(t, ξ t) = v t` and `F(t, ·)` injective is injective iff the graph of `v` meets every leaf
  `t ↦ F(t, z)` at most once; `chart_fderiv_eq` and `chart_det_ne_zero_iff`: differentiating
  `F(t, ξ t) = v t`, `D_zF ∘ Dξ = Dv - D_tF`, so with `D_zF` invertible, `det Dξ ≠ 0` iff
  `det (Dv - D_tF) ≠ 0` (transversality of the critical value to the leaves).
-/

namespace MLC.Foundations.Form

open Finset MLC.Research

noncomputable section

/-! ### R223 (1): pull-off for small `δ` -/

/-- **The pull-off alternatives for small `δ` give `PullOffs`.** -/
theorem pullOffs_of_small_delta (T : WidthTower) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h : ∀ δ : ℝ, 0 < δ → δ < δ₀ → δ < 1 →
      ∃ (n : ℕ) (K₀ : ℝ), WG1.PullOff T n K₀ ((1 - δ) / δ)) :
    WG1.PullOffs T := by
  intro C _
  set δ := min (δ₀ / 2) (1 / (|C| + 2))
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ1 : δ ≤ 1 / (|C| + 2) := min_le_right _ _
  have hδ2 : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hlt1 : 1 / (|C| + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [abs_nonneg C]
  obtain ⟨n, K₀, hP⟩ := h δ hδ0 hδ2 (lt_of_le_of_lt hδ1 hlt1)
  refine ⟨n, K₀, hP.mono ?_⟩
  have hge : |C| + 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < |C| + 2)).1 hδ1
    linarith
  have e : (1 - δ) / δ = 1 / δ - 1 := by field_simp
  rw [e]
  linarith [le_abs_self C]

/-! ### R223 (2): window counting and the parallel sum -/

/-- **Window counting**: a set `S ⊆ [0, N)` meeting every block `[i, i + k)` with `i + k ≤ N` has at
least `⌊N / k⌋` elements. -/
theorem card_ge_of_meets_blocks {N k : ℕ} (hk : 0 < k) (S : Finset ℕ) (hS : S ⊆ range N)
    (hmeet : ∀ i, i + k ≤ N → ∃ x ∈ S, i ≤ x ∧ x < i + k) : N / k ≤ S.card := by
  have hchoose : ∀ j : Fin (N / k), ∃ x ∈ S, j * k ≤ x ∧ x < j * k + k := by
    intro j
    apply hmeet
    have := j.2
    have h2 : (j + 1) * k ≤ N / k * k := Nat.mul_le_mul_right _ (by omega)
    have h3 : N / k * k ≤ N := Nat.div_mul_le_self N k
    nlinarith
  choose g hgS hg using hchoose
  have hinj : Function.Injective g := by
    intro a b hab
    have ha := hg a
    have hb := hg b
    rw [hab] at ha
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : ((a : ℕ) + 1) * k ≤ b * k := Nat.mul_le_mul_right _ h
      nlinarith [ha.2, hb.1]
    · have : ((b : ℕ) + 1) * k ≤ a * k := Nat.mul_le_mul_right _ h
      nlinarith [ha.1, hb.2]
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin (N / k)))) (t := S) g
    (fun j _ => hgS j) (fun a _ b _ h => hinj h)
  simpa using this

open MeasureTheory ENNReal in
/-- **The Type-2 widths add up in parallel**: if at least `λ/(22k)` rectangles of width `≥ C K`
live in pairwise disjoint regions and `λ ≥ 22 k t / C`, their union has width `≥ t K`. -/
theorem snakeLair_parallel {α : Type*} [MeasurableSpace α] {m : Measure α} {ι : Type*}
    (s : Finset ι) {Γ : ι → Set (Measure α)} {Ω : ι → Set α}
    (hΩ : ∀ i ∈ s, MeasurableSet (Ω i)) (hdisj : (s : Set ι).PairwiseDisjoint Ω)
    (hsupp : ∀ i ∈ s, ∀ μ ∈ Γ i, μ (Ω i)ᶜ = 0) {C K t lam k : ℝ} (hC : 0 < C) (hK : 0 ≤ K)
    (hk : 0 < k) (ht : 0 ≤ t) (hlam : 22 * k * t / C ≤ lam) (hcard : lam / (22 * k) ≤ s.card)
    (hwide : ∀ i ∈ s, ENNReal.ofReal (C * K) ≤ extWidth m (Γ i)) :
    ENNReal.ofReal (t * K) ≤ extWidth m (⋃ i ∈ s, Γ i) := by
  refine le_trans ?_ (extWidth_parallel_finset s hΩ hdisj hsupp)
  refine le_trans ?_ (Finset.sum_le_sum hwide)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : t ≤ lam / (22 * k) * C := by
    rw [div_le_iff₀ hC] at hlam
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc t * K ≤ lam / (22 * k) * C * K := by gcongr
    _ ≤ s.card * C * K := by gcongr
    _ = s.card * (C * K) := by ring

/-! ### R228 (a): the preperiod is at most the size of the collection -/

/-- **Preperiod bound**: for a self-map `g` of a finite collection `S` with `M` members, every
member `x` satisfies `g^{n+p} x = g^n x` for some `n < M` and `1 ≤ p ≤ M`: the least `n₁` with
`g^{n₁} x` periodic is less than `M`. -/
theorem exists_preperiod_le {β : Type*} [DecidableEq β] (S : Finset β) (g : β → β)
    (hg : ∀ x ∈ S, g x ∈ S) {x : β} (hx : x ∈ S) :
    ∃ n p : ℕ, n < S.card ∧ 1 ≤ p ∧ p ≤ S.card ∧ g^[n + p] x = g^[n] x := by
  have hall : ∀ i, g^[i] x ∈ S := by
    intro i
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hg _ ih
  have hmaps : ∀ i ∈ range (S.card + 1), g^[i] x ∈ S := fun i _ => hall i
  have hlt : S.card < (range (S.card + 1)).card := by simp
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hi' : i < S.card + 1 := by simpa using hi
  have hj' : j < S.card + 1 := by simpa using hj
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j - i, by omega, by omega, by omega, by rw [Nat.add_sub_cancel' h.le]; exact heq.symm⟩
  · exact ⟨j, i - j, by omega, by omega, by omega, by rw [Nat.add_sub_cancel' h.le]; exact heq⟩

/-! ### R230 (a): proportional splitting -/

/-- **Proportional splitting of weighted arc diagrams**: nonnegative weights `T i` on a set of arcs
with `∑ T_i ≤ X + B` split as `T_i = X_i + B_i` with `X_i, B_i ≥ 0`, `∑ X_i ≤ X`, `∑ B_i ≤ B`. -/
theorem proportional_split {A ι : Type*} (s : Finset ι) (T : ι → A → ℝ) (X B : A → ℝ)
    (hT : ∀ i a, 0 ≤ T i a) (hX : ∀ a, 0 ≤ X a) (hB : ∀ a, 0 ≤ B a)
    (hsum : ∀ a, ∑ i ∈ s, T i a ≤ X a + B a) :
    ∃ Xs Bs : ι → A → ℝ, (∀ i a, 0 ≤ Xs i a) ∧ (∀ i a, 0 ≤ Bs i a) ∧
      (∀ i a, T i a = Xs i a + Bs i a) ∧ (∀ a, ∑ i ∈ s, Xs i a ≤ X a) ∧
      ∀ a, ∑ i ∈ s, Bs i a ≤ B a := by
  classical
  refine ⟨fun i a => if X a + B a = 0 then T i a else T i a * X a / (X a + B a),
    fun i a => if X a + B a = 0 then 0 else T i a * B a / (X a + B a), ?_, ?_, ?_, ?_, ?_⟩
  · intro i a
    dsimp only
    split_ifs
    · exact hT i a
    · exact div_nonneg (mul_nonneg (hT i a) (hX a)) (add_nonneg (hX a) (hB a))
  · intro i a
    dsimp only
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hT i a) (hB a)) (add_nonneg (hX a) (hB a))
  · intro i a
    dsimp only
    split_ifs with h
    · simp
    · have hne : X a + B a ≠ 0 := h
      field_simp
  · intro a
    by_cases h : X a + B a = 0
    · simp only [h, if_true]
      have h0 : ∑ i ∈ s, T i a ≤ 0 := (hsum a).trans h.le
      linarith [hX a]
    · simp only [h, if_false]
      have hpos : 0 < X a + B a := lt_of_le_of_ne (add_nonneg (hX a) (hB a)) (Ne.symm h)
      rw [← Finset.sum_div, ← Finset.sum_mul, div_le_iff₀ hpos]
      nlinarith [hsum a, hX a]
  · intro a
    by_cases h : X a + B a = 0
    · simp [h, hB a]
    · simp only [h, if_false]
      have hpos : 0 < X a + B a := lt_of_le_of_ne (add_nonneg (hX a) (hB a)) (Ne.symm h)
      rw [← Finset.sum_div, ← Finset.sum_mul, div_le_iff₀ hpos]
      nlinarith [hsum a, hB a]

/-- **Bookkeeping of the losses**: with the proportional splitting over a finite set of arcs, the
total `L¹` loss `∑_i ‖B_i‖₁` is at most `‖B‖₁`. -/
theorem sum_norm_le {A ι : Type*} [Fintype A] (s : Finset ι) (Bs : ι → A → ℝ) (B : A → ℝ)
    (hBs : ∀ a, ∑ i ∈ s, Bs i a ≤ B a) :
    ∑ i ∈ s, ∑ a, Bs i a ≤ ∑ a, B a := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun a _ => hBs a

/-! ### R232 (c): the chart dictionary -/

/-- **Injectivity of the chart is the single intersection with the leaves.** If `F(t, ·)` is
injective and `F(t, ξ t) = v t`, then `ξ` is injective iff for every `z` there is at most one `t`
with `v t = F(t, z)`. -/
theorem chart_injective_iff {T Z W : Type*} (F : T → Z → W) (ξ : T → Z) (v : T → W)
    (hF : ∀ t, Function.Injective (F t)) (hξ : ∀ t, F t (ξ t) = v t) :
    Function.Injective ξ ↔ ∀ z t₁ t₂, v t₁ = F t₁ z → v t₂ = F t₂ z → t₁ = t₂ := by
  constructor
  · intro hinj z t₁ t₂ h₁ h₂
    apply hinj
    rw [hF t₁ ((hξ t₁).trans h₁), hF t₂ ((hξ t₂).trans h₂)]
  · intro h t₁ t₂ heq
    exact h (ξ t₁) t₁ t₂ (hξ t₁).symm (by rw [heq]; exact (hξ t₂).symm)

/-- Differentiating `F(t, ξ t) = v t`: `D_tF + D_zF ∘ Dξ = Dv`. -/
theorem chart_fderiv_eq {F : ℂ × ℂ → ℂ} {ξ v : ℂ → ℂ} {t : ℂ}
    {L : ℂ × ℂ →L[ℝ] ℂ} {Dξ Dv : ℂ →L[ℝ] ℂ}
    (hF : HasFDerivAt F L (t, ξ t)) (hξ : HasFDerivAt ξ Dξ t) (hv : HasFDerivAt v Dv t)
    (hFv : ∀ s, F (s, ξ s) = v s) :
    L.comp (ContinuousLinearMap.inl ℝ ℂ ℂ) + (L.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)).comp Dξ =
      Dv := by
  have h1 : HasFDerivAt (fun s => F (s, ξ s)) (L.comp ((ContinuousLinearMap.id ℝ ℂ).prod Dξ)) t :=
    hF.comp t ((hasFDerivAt_id t).prodMk hξ)
  have h2 : HasFDerivAt (fun s => F (s, ξ s)) Dv t := by
    have : (fun s => F (s, ξ s)) = v := funext hFv
    rw [this]; exact hv
  rw [← h1.unique h2]
  ext1 w
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_id', id_eq]
  rw [← map_add]
  simp

/-- **Jacobian and transversality**: with `D_zF` invertible, `det Dξ ≠ 0` iff
`det (Dv - D_tF) ≠ 0`. -/
theorem chart_det_ne_zero_iff {Dt Dz Dξ Dv : ℂ →L[ℝ] ℂ} (hDz : Dz.det ≠ 0)
    (h : Dt + Dz.comp Dξ = Dv) : Dξ.det ≠ 0 ↔ (Dv - Dt).det ≠ 0 := by
  have e : Dv - Dt = Dz.comp Dξ := by rw [← h]; abel
  have hc : (Dz.comp Dξ).det = Dz.det * Dξ.det := by
    show LinearMap.det ((Dz : ℂ →ₗ[ℝ] ℂ).comp (Dξ : ℂ →ₗ[ℝ] ℂ)) = _
    exact LinearMap.det_comp _ _
  rw [e, hc]
  constructor
  · intro h1; exact mul_ne_zero hDz h1
  · intro h1 h2; exact h1 (by rw [h2, mul_zero])

end

end MLC.Foundations.Form
