import Mlc.Research.PlaneRegions

/-!
# Pull-backs of regions bounded by several pairs of rays

* `side_local`: near a common landing point `w ≠ 0` of the rays `a`, `b`, a point `x ∈ K_c` whose image is inside the image pair is inside
  the pair. There is no condition on the length of the sector; `side_local_iterate` is the version for `f_c^N`.
* **`region_subset_image`**: let `X₀` be `K_c` without the sides of the pairs `(A_d, B_d)`, and let `Φ` be a branch of the inverse of `f_c^N` on
  a neighbourhood of `X₀`. If the pairs `(a_d, b_d)` at `Φ(v_d)` are preimages of the pairs `(A_d, B_d)` at `v_d`, then `K_c` without the sides
  of the pairs `(a_d, b_d)` is inside `Φ(X₀)`. The proof is a clopen argument in this connected set; the pairs may be in any number of
  sectors, and their sides may contain the critical point.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-- The pair of angles `b - a = 1/2` lands together only at the critical point. -/
lemma sub_ne_half (hc : c ∈ MandelbrotSet) {a b : ℝ} {w : ℂ} (ha : Lands c a w) (hb : Lands c b w) (hw : w ≠ 0) : b ≠ a + 1 / 2 := by
  rintro rfl
  have h1 : Lands c (a + 1 / 2) (-w) := tendsto_dynRay_add_int 0 (by push_cast; ring) (Lands.neg hc ha 0)
  exact hw (self_eq_neg.1 (tendsto_nhds_unique hb h1))

/-- A point of `K_c` off a side and different from the landing point is on the opposite side. -/
lemma opposite_of_not_side' (hc : c ∈ MandelbrotSet) {a b : ℝ} {w x : ℂ} (hab : a < b) (hba : b < a + 1) (ha : Lands c a w)
    (hb : Lands c b w) (hxK : x ∈ K c) (hxw : x ≠ w) (hx : ¬ PtSide (psiU c) a b w x) : PtSide (psiU c) b (a + 1) w x :=
  (side_or_opposite hc hab hba ha hb fun h => hxw (rayGraph_inter_K hc h hxK)).resolve_left hx

/-- **The side near the landing point**, for one step. -/
theorem side_local (hc : c ∈ MandelbrotSet) {a b a' b' : ℝ} {w : ℂ} {i i' : ℤ} (hab : a < b) (hba : b < a + 1)
    (ea : a' = 2 * a + i) (eb : b' = 2 * b + i') (h1 : a' < b') (h2 : b' < a' + 1) (ha : Lands c a w) (hb : Lands c b w) (hw : w ≠ 0) :
    ∀ᶠ x in 𝓝 w, x ∈ K c → PtSide (psiU c) a' b' (fc c w) (fc c x) → PtSide (psiU c) a b w x := by
  have hψ := isInvBottcher_psiU hc
  have hwK := landing_mem_K hc ha
  rcases lt_trichotomy b (a + 1 / 2) with h | h | h
  · -- a short sector: the other preimage is far away
    have hii : i' = i := by
      have g1 : ((i' - i : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have g2 : ((-1 : ℤ) : ℝ) < ((i' - i : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 g1
      have := Int.cast_lt.1 g2
      omega
    subst hii
    have hnK : -w ∈ K c := by rw [← fc_mem_K_iff, fc_neg]; exact fc_mem_K_iff.2 hwK
    have hnl : Lands c (a + 1 / 2) (-w) := tendsto_dynRay_add_int 0 (by push_cast; ring) (Lands.neg hc ha 0)
    have hno : -w ∈ sideSet c b (a + 1) w := by
      refine opposite_of_not_side' hc hab hba ha hb hnK (fun e => hw (self_eq_neg.1 e.symm)) fun hs => ?_
      obtain ⟨m, hm1, hm2⟩ := PtSide.angle hc hab hba ha hb hs hnl
      have g1 : (m : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
      have g2 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith
      have := Int.cast_lt.1 g1
      have := Int.cast_lt.1 g2
      omega
    have hev : ∀ᶠ x in 𝓝 w, -x ∈ sideSet c b (a + 1) w :=
      continuous_neg.continuousAt.preimage_mem_nhds ((isOpen_sideSet hc hba (by linarith) hb ha.add_one).mem_nhds hno)
    filter_upwards [hev] with x hx _ hs
    have hs' := PtSide.add_int hs (-i')
    rw [ea, eb, show 2 * a + (i' : ℝ) + ((-i' : ℤ) : ℝ) = 2 * a by push_cast; ring,
      show 2 * b + (i' : ℝ) + ((-i' : ℤ) : ℝ) = 2 * b by push_cast; ring] at hs'
    obtain ⟨y, hy, hyx⟩ : fc c x ∈ fc c '' {p | PtSide (psiU c) a b w p} := by
      rw [image_fc_ptSide hψ hc hab h (tendsto_extRay_of_dynRay ha) (tendsto_extRay_of_dynRay hb)]; exact hs'
    rcases fc_eq_fc_iff.1 hyx with e | e
    · exact e ▸ hy
    · exact (not_side_opposite hc hab hba ha hb (e ▸ hy) hx).elim
  · exact (sub_ne_half hc ha hb hw h).elim
  · -- a long sector: the opposite side is short
    have hii : i' = i - 1 := by
      have g1 : ((i' - i : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
      have g2 : ((-2 : ℤ) : ℝ) < ((i' - i : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 g1
      have := Int.cast_lt.1 g2
      omega
    refine Eventually.of_forall fun x hxK hs => ?_
    have la : Lands c a' (fc c w) := tendsto_dynRay_add_int i ea (tendsto_dynRay_double hc ha)
    have lb : Lands c b' (fc c w) := tendsto_dynRay_add_int i' eb (tendsto_dynRay_double hc hb)
    by_contra hx
    by_cases hxw : x = w
    · rw [hxw] at hs; exact PtSide.not_mem hs (Or.inl rfl)
    have ho := opposite_of_not_side' hc hab hba ha hb hxK hxw hx
    have hm := PtSide.add_int (PtSide.map_fc hψ hc (by linarith) (tendsto_extRay_of_dynRay hb)
      (tendsto_extRay_of_dynRay ha.add_one) ho) i'
    refine not_side_opposite hc h1 h2 la lb hs ?_
    rwa [← eb, show 2 * (a + 1) + (i' : ℝ) = a' + 1 by rw [ea, hii]; push_cast; ring] at hm

/-- **The side near the landing point**, for `f_c^N`. -/
theorem side_local_iterate (hc : c ∈ MandelbrotSet) {A B : ℝ} (hAB : A < B) (hBA : B < A + 1) (N : ℕ) : ∀ {a b : ℝ} {w : ℂ} {i i' : ℤ},
    a < b → b < a + 1 → A = 2 ^ N * a + i → B = 2 ^ N * b + i' → Lands c a w → Lands c b w → (∀ j < N, (fc c)^[j] w ≠ 0) →
    ∀ᶠ x in 𝓝 w, x ∈ K c → PtSide (psiU c) A B ((fc c)^[N] w) ((fc c)^[N] x) → PtSide (psiU c) a b w x := by
  induction N with
  | zero =>
    intro a b w i i' hab hba eA eB _ _ _
    rw [pow_zero, one_mul] at eA eB
    have hii : i' = i := by
      have g1 : ((i' - i : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have g2 : ((-1 : ℤ) : ℝ) < ((i' - i : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_lt.1 g1
      have := Int.cast_lt.1 g2
      omega
    refine Eventually.of_forall fun x _ hs => ?_
    have := PtSide.add_int hs (-i)
    rwa [eA, eB, hii, show a + (i : ℝ) + ((-i : ℤ) : ℝ) = a by push_cast; ring,
      show b + (i : ℝ) + ((-i : ℤ) : ℝ) = b by push_cast; ring] at this
  | succ N ih =>
    intro a b w i i' hab hba eA eB ha hb hz
    have hw : w ≠ 0 := hz 0 (Nat.succ_pos N)
    obtain ⟨e, he1, he2⟩ : ∃ e : ℤ, 2 * a < 2 * b + e ∧ 2 * b + e < 2 * a + 1 := by
      rcases lt_trichotomy b (a + 1 / 2) with h | h | h
      · exact ⟨0, by push_cast; linarith, by push_cast; linarith⟩
      · exact (sub_ne_half hc ha hb hw h).elim
      · exact ⟨-1, by push_cast; linarith, by push_cast; linarith⟩
    have la := tendsto_dynRay_double hc ha
    have lb : Lands c (2 * b + e) (fc c w) := tendsto_dynRay_add_int e rfl (tendsto_dynRay_double hc hb)
    have h1 := ih (a := 2 * a) (b := 2 * b + e) (w := fc c w) (i := i) (i' := i' - 2 ^ N * e) he1 he2
      (by rw [eA, pow_succ]; ring) (by rw [eB, pow_succ]; push_cast; ring) la lb
      fun j hj => by rw [← Function.iterate_succ_apply]; exact hz (j + 1) (by omega)
    have hcont : Tendsto (fc c) (𝓝 w) (𝓝 (fc c w)) := (by unfold fc; fun_prop : Continuous (fc c)).continuousAt
    have h2 := side_local hc (i := 0) (i' := e) hab hba (by push_cast; ring) rfl he1 he2 ha hb hw
    filter_upwards [hcont.eventually h1, h2] with x hx1 hx2 hxK hs
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at hs
    exact hx2 hxK (hx1 (fc_mem_K_iff.2 hxK) hs)

lemma iterate_mem_K {n : ℕ} {x : ℂ} (hx : x ∈ K c) : (fc c)^[n] x ∈ K c := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact fc_mem_K_iff.2 ih

/-- `K_c` without the sides of finitely many pairs. -/
def regionK (c : ℂ) {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (w : ι → ℂ) : Set ℂ := K c \ ⋃ d ∈ S, sideSet c (a d) (b d) (w d)

lemma mem_regionK {ι : Type*} {S : Finset ι} {a b : ι → ℝ} {w : ι → ℂ} {x : ℂ} :
    x ∈ regionK c S a b w ↔ x ∈ K c ∧ ∀ d ∈ S, ¬ PtSide (psiU c) (a d) (b d) (w d) x := by
  simp only [regionK, sideSet, Set.mem_sdiff, mem_iUnion, not_exists, mem_ofPred_eq]

/-- **The region of the pulled-back pairs is inside the image of the branch.** -/
theorem region_subset_image {ι : Type*} (hc : c ∈ MandelbrotSet) (S : Finset ι) {A B a b : ι → ℝ} {v w : ι → ℂ} {N : ℕ} {Φ : ℂ → ℂ}
    {O : Set ℂ} (hO : IsOpen O) (hXO : regionK c S A B v ⊆ O) (hΦc : ContinuousOn Φ O) (hΦ : ∀ u ∈ O, (fc c)^[N] (Φ u) = u)
    (hΦd : ∀ u ∈ O, deriv ((fc c)^[N]) (Φ u) ≠ 0) (hAB : ∀ d ∈ S, A d < B d ∧ B d < A d + 1) (hab : ∀ d ∈ S, a d < b d ∧ b d < a d + 1)
    (hang : ∀ d ∈ S, (∃ i : ℤ, A d = 2 ^ N * a d + i) ∧ ∃ i : ℤ, B d = 2 ^ N * b d + i)
    (hv : ∀ d ∈ S, Lands c (A d) (v d) ∧ Lands c (B d) (v d)) (hw : ∀ d ∈ S, Lands c (a d) (w d) ∧ Lands c (b d) (w d))
    (hvw : ∀ d ∈ S, w d = Φ (v d)) {ζ : ℂ} (hζ : ζ ∈ regionK c S A B v) (hζ' : ∀ d ∈ S, ¬ PtSide (psiU c) (a d) (b d) (w d) (Φ ζ)) :
    regionK c S a b w ⊆ Φ '' regionK c S A B v := by
  have hoA : ∀ d ∈ S, IsOpen (sideSet c (A d) (B d) (v d)) := fun d hd =>
    isOpen_sideSet hc (hAB d hd).1 (hAB d hd).2 (hv d hd).1 (hv d hd).2
  have hXc : IsCompact (regionK c S A B v) := (filled_julia_set_compact c).diff (isOpen_biUnion hoA)
  set Y := Φ '' regionK c S A B v with hY
  have hYc : IsClosed Y := (hXc.image_of_continuousOn (hΦc.mono hXO)).isClosed
  have hKΦ : ∀ u ∈ regionK c S A B v, Φ u ∈ K c := fun u hu => by
    have h1 := (mem_regionK.1 hu).1
    have : ∀ n : ℕ, ∀ x, (fc c)^[n] x ∈ K c → x ∈ K c := by
      intro n
      induction n with
      | zero => exact fun x hx => hx
      | succ n ih => exact fun x hx => ih x (fc_mem_K_iff.1 (by rwa [Function.iterate_succ_apply'] at hx))
    exact this N _ (by rw [hΦ u (hXO hu)]; exact h1)
  have hconn : IsPreconnected (regionK c S a b w) := isPreconnected_K_diff_sides hc S hab hw (hKΦ ζ hζ) hζ'
  -- `Y` is relatively open
  have hopen : ∀ y ∈ Y, ∀ᶠ x in 𝓝 y, x ∈ regionK c S a b w → x ∈ Y := by
    rintro _ ⟨u, hu, rfl⟩
    have huO := hXO hu
    have hu' := mem_regionK.1 hu
    obtain ⟨μ, hμ, ρ, hρ, δ, hδ, hinj⟩ := iterate_injective_near (hΦd u huO)
    have hcF : ContinuousAt ((fc c)^[N]) (Φ u) := (continuous_iterate_fc c N).continuousAt
    have hlim : Tendsto ((fc c)^[N]) (𝓝 (Φ u)) (𝓝 u) := by
      have := hcF.tendsto; rwa [hΦ u huO] at this
    have hΦu : ContinuousAt Φ u := hΦc.continuousAt (hO.mem_nhds huO)
    have h1 : ∀ᶠ x in 𝓝 (Φ u), ‖x - Φ u‖ < ρ := by
      have := ball_mem_nhds (Φ u) hρ
      filter_upwards [this] with x hx using mem_ball_iff_norm.1 hx
    have h2 : ∀ᶠ x in 𝓝 (Φ u), ‖Φ ((fc c)^[N] x) - Φ u‖ < ρ := (hΦu.tendsto.comp hlim).eventually h1
    have h3 : ∀ᶠ x in 𝓝 (Φ u), (fc c)^[N] x ∈ O := hlim.eventually (hO.mem_nhds huO)
    have h4 : ∀ᶠ x in 𝓝 (Φ u), ∀ d ∈ S, x ∈ K c → PtSide (psiU c) (A d) (B d) (v d) ((fc c)^[N] x) →
        PtSide (psiU c) (a d) (b d) (w d) x := by
      rw [Finset.eventually_all]
      intro d hd
      by_cases huv : u = v d
      · obtain ⟨⟨i, ei⟩, i', ei'⟩ := hang d hd
        have hz : ∀ j < N, (fc c)^[j] (w d) ≠ 0 := fun j hj h0 => hΦd u huO
          ((MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ N).2 ⟨j, hj, by rw [huv, ← hvw d hd]; exact h0⟩)
        have := side_local_iterate hc (hAB d hd).1 (hAB d hd).2 N (hab d hd).1 (hab d hd).2 ei ei' (hw d hd).1 (hw d hd).2 hz
        rw [show (fc c)^[N] (w d) = v d by rw [hvw d hd, hΦ _ (huv ▸ huO)], hvw d hd, ← huv, ] at this
        rw [hvw d hd, ← huv]
        exact this
      · have hopp : u ∈ sideSet c (B d) (A d + 1) (v d) :=
          opposite_of_not_side' hc (hAB d hd).1 (hAB d hd).2 (hv d hd).1 (hv d hd).2 hu'.1 huv (hu'.2 d hd)
        have ho := isOpen_sideSet hc (hAB d hd).2 (by linarith [(hAB d hd).1]) (hv d hd).2 (hv d hd).1.add_one
        filter_upwards [hlim.eventually (ho.mem_nhds hopp)] with x hx _ hs
        exact (not_side_opposite hc (hAB d hd).1 (hAB d hd).2 (hv d hd).1 (hv d hd).2 hs hx).elim
    filter_upwards [h1, h2, h3, h4] with x g1 g2 g3 g4 hx
    have hx' := mem_regionK.1 hx
    have hX0 : (fc c)^[N] x ∈ regionK c S A B v :=
      mem_regionK.2 ⟨iterate_mem_K hx'.1, fun d hd hs => hx'.2 d hd (g4 d hd hx'.1 hs)⟩
    refine ⟨(fc c)^[N] x, hX0, ?_⟩
    exact iterate_local_inverse_unique hμ (hinj c (by simpa using hδ)) g2.le g1.le (hΦ _ g3)
  set W := interior {x | x ∈ regionK c S a b w → x ∈ Y} with hW
  intro x hx
  by_contra hxY
  obtain ⟨z, hz, hzW, hzY⟩ := hconn W Yᶜ isOpen_interior hYc.isOpen_compl
    (fun z _ => by
      by_cases h : z ∈ Y
      · exact Or.inl (mem_interior_iff_mem_nhds.2 (hopen z h))
      · exact Or.inr h)
    ⟨Φ ζ, mem_regionK.2 ⟨hKΦ ζ hζ, hζ'⟩, mem_interior_iff_mem_nhds.2 (hopen _ (mem_image_of_mem _ hζ))⟩ ⟨x, hx, hxY⟩
  exact hzY (interior_subset hzW hz)

end

end MLC.Quadratic
