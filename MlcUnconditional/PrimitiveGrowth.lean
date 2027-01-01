import MlcUnconditional.VerticalLifts
import MlcUnconditional.FoldAmplification
import MlcUnconditional.PrimitiveFrame

/-!
# The capacity of a primitive level

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, the proposition on primitive levels. No code of Kurik, no result of Jaswal.

* **`Nest.capacity_growth`**: there is an absolute constant `a > 0`, and for every `k ≥ 3` a number `V₀`, such that for every primitive cycle of `k` bushes of a quadratic-like map with the range `Δ` there is a time `t₁ ≤ 3193 k` with the property: if the vertical arcs at one bush in the disc `g^(-t₁) Δ` have width at least `V ≥ V₀`, the capacity of the union of the bushes in `Δ` is at least `a k V`.
* **`Nest.annular_le`**: so the annular widths at the bushes are at most `A X / k + C(k)`, where `X` bounds the capacity of the union of the bushes in `Δ`.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic MLC.Covering

noncomputable section

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ} {Δ Γ : Set ℂ} {k : ℕ} {K : Fin k → Set ℂ} {next : Fin k → Fin k}

/-- The width of the vertical arcs at a bush is not more than at its preimages, at later times. -/
lemma Nest.width_vertical_lifts (H : Nest ω c Δ Γ K next) (r : ℕ) : ∀ (t : ℕ) (i : Fin k), width (vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K t) (K (next^[r] i))) ≤ width (vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K (t + r)) (K i)) := by
  induction r with
  | zero => exact fun t i => le_rfl
  | succ r ih =>
    intro t i
    rw [Function.iterate_succ_apply]
    refine (ih t (next i)).trans ?_
    exact H.width_vertical_lift (t + r) i

/-- The widths of the vertical arcs are finite. -/
lemma Nest.width_vertical_ne_top (H : Nest ω c Δ Γ K next) (t : ℕ) (i : Fin k) : width (vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K t) (K i)) ≠ ⊤ := by
  obtain ⟨R, hR⟩ := H.tower.bounded.closure.subset_closedBall 0
  have hB : IsCompact ((foldDisc ω c Δ t)ᶜ ∩ closedBall 0 R) := (isCompact_closedBall _ _).inter_left (H.tower.isOpen_disc t).isClosed_compl
  refine (width_bridges_lt_top (H.cyc.compact i) hB ?_ (R := R) ?_).ne
  · exact disjoint_left.2 fun z hz hz' => hz'.1 (H.sub_disc t i hz)
  · rintro _ ⟨γ, g1, g2, g3, g4, -, rfl⟩
    have hsub : γ '' Icc 0 1 ⊆ closedBall 0 R := by
      refine Subset.trans ?_ hR
      rw [← closure_Ioo (zero_ne_one' ℝ)] at g1 ⊢
      exact g1.image_closure.trans (closure_mono (image_subset_iff.2 fun y hy => H.tower.disc_anti (Nat.zero_le t) (g3 hy).1))
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine ⟨isPreconnected_Icc.image _ g1, hsub, ⟨_, ⟨0, m0, rfl⟩, g2⟩, _, ⟨1, m1, rfl⟩, ?_, hsub ⟨1, m1, rfl⟩⟩
    exact fun h => g4.2 ⟨h, g4.1.2⟩

lemma exists_pow_bound {B : ℝ} (hB : 0 < B) (N : ℕ) : ∃ Q : ℝ, 0 < Q ∧ ∀ n ≤ N, B * 4 ^ n ≤ Q :=
  ⟨B * 4 ^ N, by positivity, fun n hn => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn) hB.le⟩

/-- **The capacity of a primitive level.** -/
theorem Nest.capacity_growth_and : ∃ a : ℝ, 0 < a ∧ ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (k : ℕ), 3 ≤ k → ∃ (V₀ : ℝ) (C : ℝ≥0∞), C ≠ ⊤ ∧ ∀ (ω : ℂ ≃ₜ ℂ) (c : ℂ) (Δ Γ : Set ℂ) (K : Fin k → Set ℂ) (next : Fin k → Fin k), Nest ω c Δ Γ K next →
    ∃ t₁ ≤ 3193 * k, (∀ (V : ℝ), V₀ ≤ V → (∃ i, ENNReal.ofReal V ≤ width (vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K t₁) (K i))) → ENNReal.ofReal (a * (k * V)) ≤ cap (⋃ i, K i) Δ) ∧
      ∀ V : ℝ≥0∞, (∀ i, width (vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K t₁) (K i)) ≤ V) → ∀ i g, AnnGen (tsurf ω c Δ K 0) (K i) g → ENNReal.ofReal (Real.log g) ≤ ENNReal.ofReal A₀ * V + C := by
  obtain ⟨A₀, hA₀, hdisc⟩ := Nest.exists_discs
  obtain ⟨B, hB, hamp⟩ := amplification_fold
  set A := A₀ + 1 with hA
  have hA1 : 1 ≤ A := by linarith
  obtain ⟨Q, hQ0, hQ⟩ := exists_pow_bound hB 3194
  refine ⟨1 / (8 * A * Q), by positivity, A₀, hA₀, fun k h3 => ?_⟩
  obtain ⟨C, hC, hdisc⟩ := hdisc k h3
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨C.toReal + B + 1 + 4 * A * Q * 3194, C, hC, fun ω c Δ Γ K next N => ?_⟩
  obtain ⟨O, hO, hOd, t, ht, hcapO⟩ := hdisc ω c Δ Γ K next N
  have H := N.cyc
  have horb := N.orb
  refine ⟨t + 3166 * k, by omega, fun V hV hbig => ?_, fun V hV i => (hcapO _ V le_rfl hV i).2⟩
  set t₁ := t + 3166 * k with ht₁
  have : NeZero k := ⟨by omega⟩
  have hC0 : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  -- the largest vertical width
  obtain ⟨κ, hκ⟩ := Finite.exists_max fun i => width (vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K t₁) (K i))
  set v := (width (vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K t₁) (K κ))).toReal with hv
  have hvt := N.width_vertical_ne_top t₁ κ
  have hve : ENNReal.ofReal v = width (vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K t₁) (K κ)) := ENNReal.ofReal_toReal hvt
  have h1 : 0 < 4 * A * Q * 3194 := by positivity
  have hVv : V ≤ v := by
    obtain ⟨i, hi⟩ := hbig
    exact (ENNReal.ofReal_le_iff_le_toReal hvt).1 (hi.trans (hκ i))
  have hv0 : 0 < v := by linarith
  have hOw : ∀ i, cap (K i) (O i) < ENNReal.ofReal (2 * A * v) := fun i => by
    refine (hcapO t₁ (ENNReal.ofReal v) le_rfl (fun j => (hκ j).trans hve.ge) i).1.trans_lt ?_
    rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul hA₀.le, ← ENNReal.ofReal_add (by positivity) hC0]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have h2 : 0 < A₀ * v := by positivity
    have h4 : 2 * A * v = 2 * (A₀ * v) + 2 * v := by rw [hA]; ring
    linarith
  -- the bushes in their cyclic order
  obtain ⟨i₁, hi₁⟩ := mem_iUnion.1 H.crit
  obtain ⟨e, he, hstep, he1⟩ := exists_enum horb i₁
  have hiter : ∀ (r : ℕ) (b : ZMod k), next^[r] (e b) = e (b + r) := fun r => by
    induction r with
    | zero => intro b; simp
    | succ r ih => intro b; rw [Function.iterate_succ_apply', ih, hstep]; congr 1; push_cast; ring
  have hsum : ENNReal.ofReal (1 / (2 * A) * ((k : ℝ) * (2 * A * v))) ≤ ∑ b : ZMod k, cap (K (e b)) ((fold ω c)^[t₁ + k] ⁻¹' Δ) := by
    have hone : ∀ b : ZMod k, ENNReal.ofReal v ≤ cap (K (e b)) ((fold ω c)^[t₁ + k] ⁻¹' Δ) := fun b => by
      obtain ⟨b', hb'⟩ := he.surjective κ
      set r := (b' - b).val with hr
      have hrk : r < k := ZMod.val_lt _
      have h2 := N.width_vertical_lifts r t₁ (e b)
      rw [hiter, hr, ZMod.natCast_zmod_val, add_sub_cancel, hb', ← hve] at h2
      refine h2.trans (width_vertical_le_cap.trans (cap_mono subset_rfl fun z hz => ?_))
      exact N.tower.disc_anti (show t₁ + r ≤ t₁ + k by omega) hz
    have h2 : 1 / (2 * A) * ((k : ℝ) * (2 * A * v)) = k * v := by field_simp
    rw [h2, ENNReal.ofReal_mul hk0.le, ENNReal.ofReal_natCast]
    calc (k : ℝ≥0∞) * ENNReal.ofReal v = ∑ _b : ZMod k, ENNReal.ofReal v := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun b _ => hone b
  by_contra hno
  rw [not_le] at hno
  have hU : ⋃ b : ZMod k, K (e b) = ⋃ i, K i := he.surjective.iUnion_comp K
  have h0 : ω.symm 0 ∈ K (e 0) := by
    have h2 : c ∈ K (next (e 0)) := by rw [hstep, zero_add, he1]; exact hi₁
    exact H.prim (e 0) h2 (by show fold ω c (ω.symm 0) ∈ K (next (e 0)); rw [fold_crit]; exact h2)
  have hmaps : ∀ b : ZMod k, MapsTo (fold ω c) (K (e b)) (K (e (b + 1))) := fun b z hz => by rw [← hstep, ← H.image]; exact mem_image_of_mem _ hz
  have hcrit : ∀ j : ℕ, (fold ω c)^[j] (ω.symm 0) ∈ K (e j) := fun j => by
    induction j with
    | zero => simpa using h0
    | succ j ih => rw [Function.iterate_succ_apply']; push_cast; exact hmaps _ ih
  have h2A : 1 / (2 * A) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hfin := hamp k ω c Δ (fun b => K (e b)) (fun b => O (e b)) N.tower (fun b => H.conn _) hmaps hcrit (fun b => hO _) (fun a b hab => hOd _ _ fun h => hab (he.injective h))
    (t₁ + k) (1 / (8 * A * Q) * (k * V)) (2 * A * v) (1 / (2 * A)) (by have : 0 ≤ V := by linarith
                                                                       positivity) (by positivity) h2A (by
      rw [div_div_eq_mul_div, div_one]
      have h4 : B ≤ v := by linarith
      nlinarith) (by rw [hU]; exact hno) (fun b => hOw _) hsum
  -- the numbers
  have hdiv : (t₁ + k) / k ≤ 3194 := by
    refine Nat.div_le_of_le_mul ?_
    have : t₁ ≤ 3193 * k := by omega
    linarith
  have hm : ((t₁ + k : ℕ) : ℝ) ≤ 3194 * k := by exact_mod_cast (by omega : t₁ + k ≤ 3194 * k)
  have hW0 : 0 ≤ 1 / (8 * A * Q) * (k * V) := by have : 0 ≤ V := by linarith
                                                 positivity
  have hle : (1 / (2 * A)) ^ 2 * ((k : ℝ) * (2 * A * v)) ≤ Q * (1 / (8 * A * Q) * (k * V) + 3194 * k) := by
    refine hfin.trans ?_
    have h4 : 0 ≤ 1 / (8 * A * Q) * (k * V) + ((t₁ + k : ℕ) : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_right (hQ _ hdiv) h4).trans (mul_le_mul_of_nonneg_left (by linarith) hQ0.le)
  have e1 : (1 / (2 * A)) ^ 2 * ((k : ℝ) * (2 * A * v)) = k * v / (2 * A) := by field_simp
  have e2 : Q * (1 / (8 * A * Q) * (k * V) + 3194 * k) = k * V / (8 * A) + Q * 3194 * k := by field_simp
  rw [e1, e2] at hle
  have h5 : k * V / (8 * A) ≤ k * v / (8 * A) := by gcongr
  have h6 : k * v / (8 * A) = k * v / (2 * A) / 4 := by field_simp; ring
  have h7 : 2 * (Q * 3194 * k) < k * v / (2 * A) := by
    rw [lt_div_iff₀ (by positivity)]
    have h8 : 4 * A * Q * 3194 < v := by linarith
    calc 2 * (Q * 3194 * k) * (2 * A) = k * (4 * A * Q * 3194) := by ring
      _ < k * v := mul_lt_mul_of_pos_left h8 hk0
  have h9 : 0 < k * v / (2 * A) := by positivity
  linarith

/-- **The capacity of a primitive level.** -/
theorem Nest.capacity_growth : ∃ a : ℝ, 0 < a ∧ ∀ (k : ℕ), 3 ≤ k → ∃ V₀ : ℝ, ∀ (ω : ℂ ≃ₜ ℂ) (c : ℂ) (Δ Γ : Set ℂ) (K : Fin k → Set ℂ) (next : Fin k → Fin k), Nest ω c Δ Γ K next →
    ∃ t₁ ≤ 3193 * k, ∀ (V : ℝ), V₀ ≤ V → (∃ i, ENNReal.ofReal V ≤ width (vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K t₁) (K i))) → ENNReal.ofReal (a * (k * V)) ≤ cap (⋃ i, K i) Δ := by
  obtain ⟨a, ha, A, -, h⟩ := Nest.capacity_growth_and
  refine ⟨a, ha, fun k h3 => ?_⟩
  obtain ⟨V₀, C, -, h⟩ := h k h3
  refine ⟨V₀, fun ω c Δ Γ K next N => ?_⟩
  obtain ⟨t₁, ht, h1, -⟩ := h ω c Δ Γ K next N
  exact ⟨t₁, ht, h1⟩

/-- **The annular widths at a primitive level** are at most the capacity of the union of the `k` bushes, divided by `k`, up to an absolute factor and a term that depends on `k` only. -/
theorem Nest.annular_le : ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ), 3 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : ℂ ≃ₜ ℂ) (c : ℂ) (Δ Γ : Set ℂ) (K : Fin k → Set ℂ) (next : Fin k → Fin k), Nest ω c Δ Γ K next →
    ∀ X : ℝ, cap (⋃ i, K i) Δ < ENNReal.ofReal X → ∀ i g, AnnGen (tsurf ω c Δ K 0) (K i) g → Real.log g ≤ A / k * X + C := by
  obtain ⟨a, ha, A, hA, h⟩ := Nest.capacity_growth_and
  refine ⟨A / a, by positivity, fun k h3 => ?_⟩
  obtain ⟨V₀, C, hC, h⟩ := h k h3
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨A * |V₀| + C.toReal, by positivity, fun ω c Δ Γ K next N X hX i g hg => ?_⟩
  obtain ⟨t₁, -, h1, h2⟩ := h ω c Δ Γ K next N
  have hX0 : 0 < X := by
    by_contra h0
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h0)] at hX
    exact not_lt_zero hX
  have hv : ∀ j, width (vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K t₁) (K j)) ≤ ENNReal.ofReal (|V₀| + X / (a * k)) := fun j => by
    by_contra h3
    rw [not_le] at h3
    have h4 := h1 (|V₀| + X / (a * k)) ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity))) ⟨j, h3.le⟩
    have h5 := (ENNReal.ofReal_lt_ofReal_iff hX0).1 (h4.trans_lt hX)
    have h6 : a * (k * (|V₀| + X / (a * k))) = a * k * |V₀| + X := by field_simp
    have h7 : 0 ≤ a * k * |V₀| := by positivity
    linarith
  have h3 := h2 _ hv i g hg
  rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul hA.le, ← ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  refine h4.trans (le_of_eq ?_)
  field_simp
  ring

end

end MLC.Waves
