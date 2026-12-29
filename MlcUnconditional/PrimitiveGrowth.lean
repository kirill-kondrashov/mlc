import MlcUnconditional.VerticalLifts
import MlcUnconditional.PrimitiveFrame

/-!
# The capacity of a primitive level

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, the proposition on primitive levels. No code of Kurik, no result of Jaswal.

* `isSimplyConnected_green`: the sublevel sets of the Green function are simply connected for `c ∈ M`.
* **`PrimCycle.capacity_growth`**: there is an absolute constant `a > 0`, and for every `k ≥ 3` a number `V₀`, such that for every primitive cycle of `k` small Julia sets of `z² + c`, `c ∈ M`, there is a time `t₁ ≤ 3193 k` with the property: if the vertical arcs at one bush in `{G < 2 ^ (-t₁)}` have width at least `V ≥ V₀`, the capacity of the union of the bushes in `{G < 1}` is at least `a k V`.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic MLC.Covering

noncomputable section

lemma isSimplyConnected_green {c : ℂ} (hc : c ∈ MandelbrotSet) {s : ℝ} (hs : 0 < s) : IsSimplyConnected {z | green_function c z < s} := by
  have hG0 : green_function c 0 < s := by rw [(green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)]; exact hs
  have hO : IsOpen {z | green_function c z < s} := isOpen_lt (continuous_green_function c) continuous_const
  refine TauCeti.isSimplyConnected_of_filledHull_subset hO ⟨⟨0, hG0⟩, isPreconnected_sublevel_green hG0⟩ fun z hz => ?_
  by_contra hzU
  have hE := isPreconnected_superlevel hc hs
  have e : {z | green_function c z < s}ᶜ = {z | s ≤ green_function c z} := by ext w; simp
  have h1 : {z | s ≤ green_function c z} ⊆ connectedComponentIn {z | green_function c z < s}ᶜ z := hE.subset_connectedComponentIn (show s ≤ green_function c z from not_lt.1 hzU) e.symm.subset
  have h2 : Bornology.IsBounded {z | s ≤ green_function c z} := Bornology.IsBounded.subset hz h1
  have h3 : (univ : Set ℂ) ⊆ {z | green_function c z < s} ∪ {z | s ≤ green_function c z} := fun w _ => (lt_or_ge (green_function c w) s : _)
  exact NormedSpace.unbounded_univ ℝ ℂ (((isBounded_sublevel (c := c) s).union h2).subset h3)

variable {c : ℂ} {k : ℕ} {K : Fin k → Set ℂ} {next : Fin k → Fin k}

/-- The width of the vertical arcs at a bush is not more than at its preimages, at later times. -/
lemma PrimCycle.width_vertical_lifts (H : PrimCycle (Homeomorph.refl ℂ) c K next) (r : ℕ) : ∀ (t : ℕ) (i : Fin k), width (vertical (surface c K 1) (surf c K t) (K (next^[r] i))) ≤ width (vertical (surface c K 1) (surf c K (t + r)) (K i)) := by
  induction r with
  | zero => exact fun t i => le_rfl
  | succ r ih =>
    intro t i
    rw [Function.iterate_succ_apply]
    refine (ih t (next i)).trans ?_
    exact H.width_vertical_lift (t + r) i

/-- The widths of the vertical arcs are finite. -/
lemma PrimCycle.width_vertical_ne_top (H : PrimCycle (Homeomorph.refl ℂ) c K next) (hKJ : ∀ i, K i ⊆ MLC.Quadratic.K c) (t : ℕ) (i : Fin k) : width (vertical (surface c K 1) (surf c K t) (K i)) ≠ ⊤ := by
  obtain ⟨R, hR⟩ := (isBounded_sublevel (c := c) 1).closure.subset_closedBall 0
  have hs : (0 : ℝ) < (1 / 2) ^ t := by positivity
  have hG : Continuous (green_function c) := continuous_green_function c
  have hB : IsCompact ({z | (1 / 2 : ℝ) ^ t ≤ green_function c z} ∩ closedBall 0 R) := (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const hG)
  refine (width_bridges_lt_top (H.compact i) hB ?_ (R := R) ?_).ne
  · refine disjoint_left.2 fun z hz hz' => ?_
    have h1 : (1 / 2 : ℝ) ^ t ≤ green_function c z := hz'.1
    rw [(green_function_eq_zero_iff_mem_K c z).2 (hKJ i hz)] at h1; linarith
  · rintro _ ⟨γ, g1, g2, g3, g4, -, rfl⟩
    have hp1 : ((1 : ℝ) / 2) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hsub : γ '' Icc 0 1 ⊆ closedBall 0 R := by
      refine Subset.trans ?_ hR
      rw [← closure_Ioo (zero_ne_one' ℝ)] at g1 ⊢
      exact g1.image_closure.trans (closure_mono (image_subset_iff.2 fun y hy => lt_of_lt_of_le (g3 hy).1 hp1))
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine ⟨isPreconnected_Icc.image _ g1, hsub, ⟨_, ⟨0, m0, rfl⟩, g2⟩, _, ⟨1, m1, rfl⟩, ?_, hsub ⟨1, m1, rfl⟩⟩
    exact show (1 / 2 : ℝ) ^ t ≤ green_function c (γ 1) from not_lt.1 fun h => g4.2 ⟨h, g4.1.2⟩

lemma exists_pow_bound {B : ℝ} (hB : 0 < B) (N : ℕ) : ∃ Q : ℝ, 0 < Q ∧ ∀ n ≤ N, B * 4 ^ n ≤ Q :=
  ⟨B * 4 ^ N, by positivity, fun n hn => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hn) hB.le⟩

/-- **The capacity of a primitive level.** -/
theorem PrimCycle.capacity_growth : ∃ a : ℝ, 0 < a ∧ ∀ (k : ℕ), 3 ≤ k → ∃ V₀ : ℝ, ∀ (c : ℂ) (K : Fin k → Set ℂ) (next : Fin k → Fin k), PrimCycle (Homeomorph.refl ℂ) c K next → c ∈ MandelbrotSet → (∀ i, K i ⊆ MLC.Quadratic.K c) → (∀ i j, ∃ n, next^[n] i = j) →
    ∃ t₁ ≤ 3193 * k, ∀ (V : ℝ), V₀ ≤ V → (∃ i, ENNReal.ofReal V ≤ width (vertical (surface c K 1) (surf c K t₁) (K i))) → ENNReal.ofReal (a * (k * V)) ≤ cap (⋃ i, K i) {z | green_function c z < 1} := by
  obtain ⟨A₀, hA₀, hdisc⟩ := PrimCycle.exists_discs
  obtain ⟨B, hB, hamp⟩ := amplification_fc
  set A := A₀ + 1 with hA
  have hA1 : 1 ≤ A := by linarith
  obtain ⟨Q, hQ0, hQ⟩ := exists_pow_bound hB 3194
  refine ⟨1 / (8 * A * Q), by positivity, fun k h3 => ?_⟩
  obtain ⟨C, hC, hdisc⟩ := hdisc k h3
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨C.toReal + B + 1 + 4 * A * Q * 3194, fun c K next H hc hKJ horb => ?_⟩
  obtain ⟨O, hO, hOd, t, ht, hcapO⟩ := hdisc c K next H hc hKJ horb
  refine ⟨t + 3166 * k, by omega, fun V hV hbig => ?_⟩
  set t₁ := t + 3166 * k with ht₁
  have : NeZero k := ⟨by omega⟩
  have hC0 : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  -- the largest vertical width
  obtain ⟨κ, hκ⟩ := Finite.exists_max fun i => width (vertical (surface c K 1) (surf c K t₁) (K i))
  set v := (width (vertical (surface c K 1) (surf c K t₁) (K κ))).toReal with hv
  have hvt := H.width_vertical_ne_top hKJ t₁ κ
  have hve : ENNReal.ofReal v = width (vertical (surface c K 1) (surf c K t₁) (K κ)) := ENNReal.ofReal_toReal hvt
  have h1 : 0 < 4 * A * Q * 3194 := by positivity
  have hVv : V ≤ v := by
    obtain ⟨i, hi⟩ := hbig
    exact (ENNReal.ofReal_le_iff_le_toReal hvt).1 (hi.trans (hκ i))
  have hv0 : 0 < v := by linarith
  have hOw : ∀ i, cap (K i) (O i) < ENNReal.ofReal (2 * A * v) := fun i => by
    refine (hcapO t₁ (ENNReal.ofReal v) le_rfl (fun j => (hκ j).trans hve.ge) i).trans_lt ?_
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
  have hsum : ENNReal.ofReal (1 / (2 * A) * ((k : ℝ) * (2 * A * v))) ≤ ∑ b : ZMod k, cap (K (e b)) ((fc c)^[t₁ + k] ⁻¹' {z | green_function c z < 1}) := by
    have hone : ∀ b : ZMod k, ENNReal.ofReal v ≤ cap (K (e b)) ((fc c)^[t₁ + k] ⁻¹' {z | green_function c z < 1}) := fun b => by
      obtain ⟨b', hb'⟩ := he.surjective κ
      set r := (b' - b).val with hr
      have hrk : r < k := ZMod.val_lt _
      have h2 := H.width_vertical_lifts r t₁ (e b)
      rw [hiter, hr, ZMod.natCast_zmod_val, add_sub_cancel, hb', ← hve] at h2
      refine h2.trans (width_vertical_le_cap.trans (cap_mono subset_rfl fun z hz => ?_))
      have h4 : green_function c ((fc c)^[t₁ + k] z) < 1 := hz
      rw [green_iterate] at h4
      have h5 : ((1 : ℝ) / 2) ^ (t₁ + k) ≤ (1 / 2) ^ (t₁ + r) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      refine lt_of_lt_of_le ?_ h5
      rw [one_div, inv_pow, ← one_div, lt_div_iff₀' (by positivity)]; exact h4
    have h2 : 1 / (2 * A) * ((k : ℝ) * (2 * A * v)) = k * v := by field_simp
    rw [h2, ENNReal.ofReal_mul hk0.le, ENNReal.ofReal_natCast]
    calc (k : ℝ≥0∞) * ENNReal.ofReal v = ∑ _b : ZMod k, ENNReal.ofReal v := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun b _ => hone b
  by_contra hno
  rw [not_le] at hno
  have hU : ⋃ b : ZMod k, K (e b) = ⋃ i, K i := he.surjective.iUnion_comp K
  have h0 : (0 : ℂ) ∈ K (e 0) := by
    have h2 : c ∈ K (next (e 0)) := by rw [hstep, zero_add, he1]; exact hi₁
    exact H.prim (e 0) h2 (by show fc c 0 ∈ K (next (e 0)); rw [show fc c 0 = c by rw [fc_eq]; ring]; exact h2)
  have hmaps : ∀ b : ZMod k, MapsTo (fc c) (K (e b)) (K (e (b + 1))) := fun b z hz => by rw [← hstep, ← H.image]; exact mem_image_of_mem _ hz
  have hcrit : ∀ j : ℕ, (fc c)^[j] 0 ∈ K (e j) := fun j => by
    induction j with
    | zero => simpa using h0
    | succ j ih => rw [Function.iterate_succ_apply']; push_cast; exact hmaps _ ih
  have hD : IsOpen {z | green_function c z < 1} := isOpen_lt (continuous_green_function c) continuous_const
  have h2A : 1 / (2 * A) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hfin := hamp k c {z | green_function c z < 1} (fun b => K (e b)) (fun b => O (e b)) hD (isSimplyConnected_green hc one_pos) (isBounded_sublevel 1) (fun b => H.conn _) hmaps hcrit (fun b => hO _) (fun a b hab => hOd _ _ fun h => hab (he.injective h))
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

end

end MLC.Waves
