import Mlc.Research.OneCell

/-!
# The dynamics at the branch point `x₁`

Let `c = x₁` be the landing point of the parameter rays `9/56`, `15/56`. Its critical value falls on `-α`: the rays `9/56`, `15/56` of
`f_c` land at `c` (`TipX1`). All preimages of the pair at `c` meet the critical point, so the cells at `α` are not those of `BranchPoints`.

* `TipX1.cycle`: **the rays `10/63`, `17/63` land together**, at a repelling point `q = f_c^3(q)`. The strip between the pairs `(9/56, 15/56)`
  at `c` and `(71/448, 121/448)` contains both landing points, and `f_c^3` has an inverse branch on it.
* `TipX1.trivialFibre_q`: one cell at `q`, the pairs `(647/4032, 1081/4032)` and `(8711/32256, 5113/32256 + 1)`, which fall on `q`.
* `TipX1.trivialFibre_alpha`: one cell at `α`, the pairs `(10/63, 17/63)`, `(20/63, 34/63)`, `(40/63, 68/63)` at the cycle of `q`.
* **`TipX1.goodParam`**: `c` is a good parameter.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c α q : ℂ}

/-- The tip of the satellite copy of period `3` in the `1/3`-limb: the rays `9/56`, `15/56` of `f_c` land at the critical value. -/
structure TipX1 (c α : ℂ) : Prop where
  mem : c ∈ MandelbrotSet
  sev : SeventhsAt c α
  side : SideIn (1 / 7) (2 / 7) (1 / 7) (2 / 7) c
  l₁ : Lands c (9 / 56) c
  l₂ : Lands c (15 / 56) c

/-- The rays `10/63`, `17/63` land at `q`, of period `3`. -/
structure CycleX1 (c q : ℂ) : Prop where
  l₁ : Lands c (10 / 63) q
  l₂ : Lands c (17 / 63) q
  fix : (fc c)^[3] q = q
  rep : 1 < ‖deriv ((fc c)^[6]) q‖

namespace TipX1

lemma iter₂ (T : TipX1 c α) : (fc c)^[2] c = -α := by
  have h1 := T.l₁.iterate T.mem 2
  have h2 : Lands c (2 ^ 2 * (9 / 56)) (-α) := tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg T.mem T.sev.land₁ 0)
  exact tendsto_nhds_unique h1 h2

lemma iter₃ (T : TipX1 c α) : (fc c)^[3] c = α := by
  rw [Function.iterate_succ_apply', T.iter₂, fc_neg, T.sev.fixed]

lemma iter_add (T : TipX1 c α) (k : ℕ) : (fc c)^[k + 3] c = α := by
  rw [Function.iterate_add_apply, T.iter₃]; exact Function.iterate_fixed T.sev.fixed k

lemma critical_ne (T : TipX1 c α) (j : ℕ) : (fc c)^[j] c ≠ 0 :=
  iterate_ne_zero_of_repelling (by norm_num) (Function.iterate_fixed T.sev.fixed 3) T.iter₃ T.sev.repelling₃ j

lemma ne_zero (T : TipX1 c α) : c ≠ 0 := T.critical_ne 0

/-- A ray whose double lands at the critical value lands at the critical point. -/
lemma lands_zero (T : TipX1 c α) {θ : ℝ} {N p : ℕ} (hp : 1 ≤ p) (h : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ N * θ) = 2 ^ N * θ + m)
    (h2 : Lands c (2 * θ) c) : Lands c θ 0 := by
  have h1 := exists_lands_of_per T.mem hp h
  have e := tendsto_nhds_unique (tendsto_dynRay_double T.mem h1) h2
  have h0 : lp c θ = 0 := by
    rw [fc_eq] at e
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linear_combination e)
  rwa [h0] at h1

/-- The critical value is on the side of every pair that contains `9/56`. -/
lemma sideIn (T : TipX1 c α) {a b : ℝ} {v : ℂ} (hba : b < a + 1) (k : ℤ) (h1 : a < 9 / 56 + k) (h2 : 9 / 56 + k < b)
    (ha : Lands c a v) (hb : Lands c b v) (hv : v ≠ c) : SideIn a b a b c :=
  sideIn_iff_ptSide.2 ⟨v, tendsto_extRay_of_dynRay ha, tendsto_extRay_of_dynRay hb,
    (isInvBottcher_psiU T.mem).ptSide_of_landing hba (tendsto_extRay_of_dynRay ha) h1 h2
      (tendsto_extRay_of_dynRay (tendsto_dynRay_add_int k rfl T.l₁)) hv.symm⟩

/-- **The pull-back of a landing pair** `(2b, 2a + 1)` that contains the ray `9/56` of the critical value. -/
lemma pull (T : TipX1 c α) {a b : ℝ} {v : ℂ} (hab : a < b) {N p : ℕ} (hp : 1 ≤ p)
    (pa : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ N * a) = 2 ^ N * a + m) (pb : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ N * b) = 2 ^ N * b + m) (k : ℤ)
    (h1 : 2 * b < 9 / 56 + k) (h2 : 9 / 56 + k < 2 * a + 1) (ha : Lands c (2 * a) v) (hb : Lands c (2 * b) v) (hv : v ≠ c) :
    ∃ w, Lands c a w ∧ Lands c b w ∧ fc c w = v := by
  obtain ⟨m₁, e₁⟩ := pa
  obtain ⟨m₂, e₂⟩ := pb
  obtain ⟨w, w₁, w₂⟩ := exists_land_together_of_double T.mem hab hp e₁ e₂
    (T.sideIn (by linarith) k h1 h2 hb ha.add_one hv)
  exact ⟨w, w₁, w₂, tendsto_nhds_unique (tendsto_dynRay_double T.mem w₁) ha⟩

lemma marked_ray (T : TipX1 c α) {ϑ : ℝ} {m : ℤ} (hm : (2 : ℝ) ^ 6 * ϑ = ϑ + m) :
    ∃ z, Lands c ϑ z ∧ (fc c)^[6] z = z ∧ 1 < ‖deriv ((fc c)^[6]) z‖ :=
  exists_landing_repelling_of_preperiodic T.mem (k := 3) (q := 1) le_rfl
    (by rw [show 3 + 1 = 1 + 3 by norm_num, T.iter_add, T.iter₃]) (by norm_num) hm

/-- The ray `10/63` does not land at `α`: its period is not `3`. -/
lemma not_alpha (T : TipX1 c α) : ¬ Lands c (10 / 63) α := by
  intro h
  have hcα : c ≠ α := fun e => by
    have h1 := T.iter₂
    rw [e] at h1
    have h2 : (fc α)^[2] α = α := by
      have hf : fc α α = α := by have := T.sev.fixed; rwa [e] at this
      exact Function.iterate_fixed hf 2
    rw [h2] at h1
    exact T.sev.ne_zero (self_eq_neg.1 h1)
  obtain ⟨n, hn⟩ := dynRay_periodic_landing_period T.mem T.sev.ne_zero hcα T.sev.fixed (θ₀ := 1 / 7) (q := 3) (by norm_num) (n₀ := 1)
    (by norm_num) (by push_cast; exact T.sev.land₁) (φ := 10 / 63) (p := 6) (by norm_num) (m := 10) (by norm_num)
    (by push_cast; exact h)
  have h3 : ((9 * n : ℤ) : ℝ) = ((10 : ℤ) : ℝ) := by push_cast at hn ⊢; linarith
  have : 9 * n = 10 := by exact_mod_cast h3
  omega

/-! ## The strip -/

/-- The pair `(71/448, 121/448)` lands at a preimage `d` of the critical point under `f_c^2`. -/
lemma exists_outer (T : TipX1 c α) : ∃ d, Lands c (71 / 448) d ∧ Lands c (121 / 448) d ∧ (fc c)^[2] d = 0 := by
  have z₁ : Lands c (2 * (71 / 224)) 0 := T.lands_zero (N := 4) (p := 3) (by norm_num) ⟨71, by norm_num⟩
    (tendsto_dynRay_add_int 1 (by norm_num) T.l₂)
  have z₂ : Lands c (2 * (121 / 224)) 0 := T.lands_zero (N := 4) (p := 3) (by norm_num) ⟨121, by norm_num⟩
    (tendsto_dynRay_add_int 2 (by norm_num) T.l₁)
  obtain ⟨v, v₁, v₂, hv⟩ := T.pull (N := 5) (p := 3) (by norm_num) (by norm_num) ⟨71, by norm_num⟩ ⟨121, by norm_num⟩ 1
    (by norm_num) (by norm_num) z₁ z₂ T.ne_zero.symm
  have hvc : v ≠ c := fun e => T.critical_ne 1 (by rw [Function.iterate_one, ← e]; exact e ▸ hv)
  obtain ⟨d, d₁, d₂, hd⟩ := T.pull (a := 71 / 448) (b := 121 / 448) (N := 6) (p := 3) (by norm_num) (by norm_num) ⟨71, by norm_num⟩
    ⟨121, by norm_num⟩ 1 (by norm_num) (by norm_num) (tendsto_dynRay_add_int 0 (by norm_num) v₁)
    (tendsto_dynRay_add_int 0 (by norm_num) v₂) hvc
  exact ⟨d, d₁, d₂, by show fc c (fc c d) = 0; rw [hd, hv]⟩

/-- The strip between the pairs `(9/56, 15/56)` and `(71/448, 121/448)`. -/
def strip (c d : ℂ) : Set ℂ := sideSet c (15 / 56) (9 / 56 + 1) c ∩ sideSet c (71 / 448) (121 / 448) d

/-- The preimage of the strip under `f_c^3` in the strip. -/
def stripV (c d : ℂ) : Set ℂ := sideSet c (71 / 448) (121 / 448) d ∩ (fc c)^[3] ⁻¹' sideSet c (71 / 448) (121 / 448) d

/-- **`f_c^3` maps `stripV` bijectively onto the strip**, without critical point. -/
theorem strip_domain (T : TipX1 c α) {d : ℂ} (d₁ : Lands c (71 / 448) d) (d₂ : Lands c (121 / 448) d) (hd : (fc c)^[2] d = 0) :
    IsOpen (stripV c d) ∧ IsOpen (strip c d) ∧ IsPreconnected (strip c d) ∧ stripV c d ⊆ strip c d ∧ InjOn ((fc c)^[3]) (stripV c d) ∧
      (fc c)^[3] '' stripV c d = strip c d ∧ ∀ w ∈ stripV c d, deriv ((fc c)^[3]) w ≠ 0 := by
  have hc := T.mem
  have hψ := isInvBottcher_psiU hc
  have hdc : c ≠ d := fun e => T.critical_ne 2 (by rw [← e] at hd; exact hd)
  have o₁ := isOpen_sideSet hc (by norm_num) (by norm_num) d₁ d₂
  have o₂ : IsOpen (sideSet c (15 / 56) (9 / 56 + 1) c) := isOpen_sideSet hc (by norm_num) (by norm_num) T.l₂ T.l₁.add_one
  have e₁ := tendsto_extRay_of_dynRay d₁
  have e₂ := tendsto_extRay_of_dynRay d₂
  have f₁ := hψ.tendsto_extRay_double e₁
  have f₂ := hψ.tendsto_extRay_double e₂
  have g₁ := hψ.tendsto_extRay_double f₁
  have g₂ := hψ.tendsto_extRay_double f₂
  have hd' : fc c (fc c d) = 0 := hd
  -- the image of the side of `d` under `f`, `f²`, `f³`
  have i₁ : ∀ x, PtSide (psiU c) (71 / 448) (121 / 448) d x → PtSide (psiU c) (2 * (71 / 448)) (2 * (121 / 448)) (fc c d) (fc c x) :=
    fun x hx => PtSide.map_fc hψ hc (by norm_num) e₁ e₂ hx
  have i₂ : ∀ x, PtSide (psiU c) (71 / 448) (121 / 448) d x →
      PtSide (psiU c) (2 * (2 * (71 / 448))) (2 * (2 * (121 / 448))) (fc c (fc c d)) (fc c (fc c x)) :=
    fun x hx => PtSide.map_fc hψ hc (by norm_num) f₁ f₂ (i₁ x hx)
  have himg : (fc c)^[3] '' sideSet c (71 / 448) (121 / 448) d = sideSet c (15 / 56) (9 / 56 + 1) c := by
    have h1 := image_fc_ptSide hψ hc (by norm_num) (by norm_num) e₁ e₂
    have h2 := image_fc_ptSide hψ hc (by norm_num) (by norm_num) f₁ f₂
    have h3 := image_fc_ptSide hψ hc (by norm_num) (by norm_num) g₁ g₂
    have e : (fc c)^[3] = fc c ∘ fc c ∘ fc c := rfl
    unfold sideSet
    rw [e, image_comp, image_comp, h1, h2, h3, hd', fc_zero_eq]
    ext y
    constructor
    · intro hy
      have := PtSide.add_int hy (-1)
      convert this using 1; norm_num
    · intro hy
      have := PtSide.add_int hy 1
      convert this using 1; norm_num
  have hinj : InjOn ((fc c)^[3]) (sideSet c (71 / 448) (121 / 448) d) := by
    intro x hx y hy e
    exact injOn_fc_ptSide hψ hc (by norm_num) e₁ e₂ hx hy (injOn_fc_ptSide hψ hc (by norm_num) f₁ f₂ (i₁ x hx) (i₁ y hy)
      (injOn_fc_ptSide hψ hc (by norm_num) g₁ g₂ (i₂ x hx) (i₂ y hy) e))
  have hno : ∀ {a b : ℝ} {u : ℂ}, b < a + 1 / 2 → Tendsto (extRay (psiU c) a) (𝓝[>] 0) (𝓝 u) → Tendsto (extRay (psiU c) b) (𝓝[>] 0) (𝓝 u) →
      ¬ PtSide (psiU c) a b u 0 := fun h h1 h2 h0 => PtSide.not_neg_of_lt hψ hc h h1 h2 h0 (by rw [neg_zero]; exact h0)
  refine ⟨o₁.inter (o₁.preimage (continuous_iterate_fc c 3)), o₂.inter o₁, ?_, ?_, hinj.mono fun x hx => hx.1, ?_, ?_⟩
  · exact isPreconnected_strip hc (by norm_num) (by norm_num) (by norm_num) (by norm_num) T.l₁ T.l₂ d₁ d₂ hdc
  · rintro x ⟨hx, hx3⟩
    refine ⟨?_, hx⟩
    -- off the pair at `c`, since `f³` maps this pair to the sector `(2/7, 8/7)` of `α`
    have hxs : ∀ y, PtSide (psiU c) (9 / 56) (15 / 56) c y → PtSide (psiU c) (2 / 7) (8 / 7) α ((fc c)^[3] y) := by
      intro y hy
      have c₁ := tendsto_extRay_of_dynRay T.l₁
      have c₂ := tendsto_extRay_of_dynRay T.l₂
      have k₁ := hψ.tendsto_extRay_double c₁
      have k₂ := hψ.tendsto_extRay_double c₂
      have h1 := PtSide.map_fc hψ hc (by norm_num) c₁ c₂ hy
      have h2 := PtSide.map_fc hψ hc (by norm_num) k₁ k₂ h1
      have h3 := PtSide.map_fc hψ hc (by norm_num) (hψ.tendsto_extRay_double k₁) (hψ.tendsto_extRay_double k₂) h2
      have h4 := PtSide.add_int h3 (-1)
      rw [show fc c (fc c (fc c c)) = α from T.iter₃] at h4
      convert h4 using 1 <;> norm_num
    have a₂ := tendsto_extRay_of_dynRay T.sev.land₂
    have a₁ : Tendsto (extRay (psiU c) (1 / 7)) (𝓝[>] 0) (𝓝 α) := tendsto_extRay_of_dynRay T.sev.land₁
    have hin : PtSide (psiU c) (1 / 7) (2 / 7) α ((fc c)^[3] x) :=
      PtSide.mono hψ hc (by norm_num) (by norm_num) (by norm_num) e₁ e₂ a₂ hx3
    have hopp : ∀ {y}, PtSide (psiU c) (1 / 7) (2 / 7) α y → PtSide (psiU c) (2 / 7) (8 / 7) α y → False := fun h1 h2 =>
      hψ.not_ptSide_opposite (by norm_num) (by norm_num) a₁ a₂ h1 (by convert h2 using 1; norm_num)
    refine (side_or_opposite hc (by norm_num) (by norm_num) T.l₁ T.l₂ fun hΓ => ?_).resolve_left fun h => hopp hin (hxs x h)
    -- on the graph of the pair at `c`
    have m1 := fc_mem_rayGraph hψ (fc_mem_rayGraph hψ (fc_mem_rayGraph hψ hΓ))
    rw [show fc c (fc c (fc c c)) = α from T.iter₃] at m1
    refine PtSide.not_mem hin ?_
    have r₁ : extRay (psiU c) (2 * (2 * (2 * (9 / 56)))) = extRay (psiU c) (2 / 7) := by
      funext s; rw [← extRay_add_int (psiU c) (2 / 7) 1 s]; congr 1; norm_num
    have r₂ : extRay (psiU c) (2 * (2 * (2 * (15 / 56)))) = extRay (psiU c) (1 / 7) := by
      funext s; rw [← extRay_add_int (psiU c) (1 / 7) 2 s]; congr 1; norm_num
    unfold rayGraph at m1 ⊢
    rw [r₁, r₂] at m1
    rcases m1 with e | ⟨s, hs, e | e⟩
    · exact Or.inl e
    · exact Or.inr ⟨s, hs, Or.inr e⟩
    · exact Or.inr ⟨s, hs, Or.inl e⟩
  · ext y
    constructor
    · rintro ⟨x, ⟨hx, hx3⟩, rfl⟩
      exact ⟨himg ▸ mem_image_of_mem _ hx, hx3⟩
    · rintro ⟨h1, h2⟩
      rw [← himg] at h1
      obtain ⟨x, hx, rfl⟩ := h1
      exact ⟨x, ⟨hx, h2⟩, rfl⟩
  · rintro w ⟨hw, -⟩ h0
    obtain ⟨j, hj, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 h0
    interval_cases j
    · have : w = 0 := h0
      exact hno (by norm_num) e₁ e₂ (this ▸ hw)
    · have h0 : fc c w = 0 := h0
      have := i₁ w hw
      rw [h0] at this
      exact hno (by norm_num) f₁ f₂ this
    · have h0 : fc c (fc c w) = 0 := h0
      have := i₂ w hw
      rw [h0] at this
      exact hno (by norm_num) g₁ g₂ this

/-- An orbit of period `6` through the critical point falls on `α`. -/
lemma eq_alpha_of_hits (T : TipX1 c α) {z : ℂ} (hz : (fc c)^[6] z = z) {j : ℕ} (h0 : (fc c)^[j] z = 0) : z = α := by
  have h1 : (fc c)^[j + 1] z = c := by rw [Function.iterate_succ_apply', h0, fc_zero_eq]
  have h2 : (fc c)^[5 * j + 2 + 3 + (j + 1)] z = α := by rw [Function.iterate_add_apply, h1]; exact T.iter_add _
  rw [show 5 * j + 2 + 3 + (j + 1) = 6 * (j + 1) by ring, Function.iterate_mul, Function.iterate_fixed hz] at h2
  exact h2

/-- **The rays `10/63`, `17/63` land together**, at a repelling point of period `3`. -/
theorem cycle (T : TipX1 c α) : ∃ q, CycleX1 c q := by
  have hc := T.mem
  have hψ := isInvBottcher_psiU hc
  obtain ⟨d, d₁, d₂, hd⟩ := T.exists_outer
  obtain ⟨hVo, hUo, hUc, hVU, hinj, himg, hcrit⟩ := T.strip_domain d₁ d₂ hd
  obtain ⟨q, q₁, q₆, qr⟩ := T.marked_ray (ϑ := 10 / 63) (m := 10) (by norm_num)
  obtain ⟨q', q₁', q₆', -⟩ := T.marked_ray (ϑ := 17 / 63) (m := 17) (by norm_num)
  have e₁ : (fc c)^[3] q = q' := tendsto_nhds_unique (q₁.iterate hc 3) (tendsto_dynRay_add_int 1 (by norm_num) q₁')
  have e₂ : (fc c)^[3] q' = q := tendsto_nhds_unique (q₁'.iterate hc 3) (tendsto_dynRay_add_int 2 (by norm_num) q₁)
  have hqα : q ≠ α := fun e => T.not_alpha (e ▸ q₁)
  have hq'α : q' ≠ α := fun e => hqα (by rw [← e₂, e]; exact Function.iterate_fixed T.sev.fixed 3)
  have hqd : q ≠ d := fun e => hqα (T.eq_alpha_of_hits q₆ (j := 2) (by rw [e]; exact hd))
  have hq'd : q' ≠ d := fun e => hq'α (T.eq_alpha_of_hits q₆' (j := 2) (by rw [e]; exact hd))
  have s₁ : q ∈ sideSet c (71 / 448) (121 / 448) d :=
    hψ.ptSide_of_landing (by norm_num) (tendsto_extRay_of_dynRay d₁) (by norm_num) (by norm_num) (tendsto_extRay_of_dynRay q₁) hqd
  have s₂ : q' ∈ sideSet c (71 / 448) (121 / 448) d :=
    hψ.ptSide_of_landing (by norm_num) (tendsto_extRay_of_dynRay d₁) (by norm_num) (by norm_num) (tendsto_extRay_of_dynRay q₁') hq'd
  have v₁ : q ∈ stripV c d := ⟨s₁, by rw [mem_preimage, e₁]; exact s₂⟩
  have v₂ : q' ∈ stripV c d := ⟨s₂, by rw [mem_preimage, e₂]; exact s₁⟩
  have hh : ∀ x, (fc c)^[6] x = (fc c)^[3] ((fc c)^[3] x) := fun x => Function.iterate_add_apply _ 3 3 x
  have key : q' = q := by
    refine eq_of_fixed_of_branch (M := 6) (V := stripV c d ∩ (fc c)^[3] ⁻¹' stripV c d) (U := strip c d)
      (hVo.inter (hVo.preimage (continuous_iterate_fc c 3))) hUo hUc (fun x hx => hVU hx.1) ?_ ?_ ?_
      ⟨v₁, by rw [mem_preimage, e₁]; exact v₂⟩ q₆ qr ⟨v₂, by rw [mem_preimage, e₂]; exact v₁⟩ q₆'
    · intro x hx y hy e
      rw [hh, hh] at e
      exact hinj hx.1 hy.1 (hinj hx.2 hy.2 e)
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hh, ← himg]; exact mem_image_of_mem _ hx.2
      · intro hy
        rw [← himg] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        have hx' := hVU hx
        rw [← himg] at hx'
        obtain ⟨w, hw, rfl⟩ := hx'
        exact ⟨w, ⟨hw, hx⟩, hh w⟩
    · intro w hw h0
      obtain ⟨j, hj, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 h0
      rcases lt_or_ge j 3 with h | h
      · exact hcrit _ hw.1 ((MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).2 ⟨j, h, h0⟩)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [add_comm, Function.iterate_add_apply] at h0
        exact hcrit _ hw.2 ((MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).2 ⟨i, by omega, h0⟩)
  subst key
  exact ⟨q', q₁, q₁', e₁, qr⟩

/-! ## The points that fall on `q` -/

section Q

variable (T : TipX1 c α) (Q : CycleX1 c q)
include T Q

lemma q_ne_alpha : q ≠ α := fun e => T.not_alpha (e ▸ Q.l₁)

omit T in
lemma q_fix₆ : (fc c)^[6] q = q := by
  rw [show 6 = 3 + 3 by norm_num, Function.iterate_add_apply, Q.fix, Q.fix]

lemma orbit_c_ne (j : ℕ) : (fc c)^[j] c ≠ q := by
  intro h
  have h1 : (fc c)^[(j + 3) + 3] c = α := T.iter_add _
  rw [show j + 3 + 3 = 6 + j by ring, Function.iterate_add_apply, h, q_fix₆ Q] at h1
  exact T.q_ne_alpha Q h1

lemma ne_c_of_falls {m : ℕ} {v : ℂ} (h : (fc c)^[m] v = q) : v ≠ c := fun e => T.orbit_c_ne Q m (e ▸ h)

lemma ne_zero_of_falls {m : ℕ} {v : ℂ} (h : (fc c)^[m] v = q) {j : ℕ} (hj : j < m) : (fc c)^[j] v ≠ 0 := by
  intro h0
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [show j + i + 1 = i + (j + 1) by ring, Function.iterate_add_apply, Function.iterate_succ_apply', h0, fc_zero_eq] at h
  exact T.orbit_c_ne Q i h

lemma deriv_ne_of_falls {m : ℕ} {v : ℂ} (h : (fc c)^[m] v = q) : deriv ((fc c)^[m]) v ≠ 0 := fun h0 => by
  obtain ⟨j, hj, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 h0
  exact T.ne_zero_of_falls Q h hj h0

/-- The pairs of the cell at `q`: `t₀` falls on `q` after `6` steps, `t₁` after `9`; both pass through `-f_c^2(q)`. -/
lemma exists_pairs_q : ∃ t₀ t₁, Lands c (647 / 4032) t₀ ∧ Lands c (1081 / 4032) t₀ ∧ (fc c)^[6] t₀ = q ∧ t₀ ≠ q ∧
    Lands c (5113 / 32256) t₁ ∧ Lands c (8711 / 32256) t₁ ∧ (fc c)^[9] t₁ = q ∧ t₁ ≠ q := by
  have ze : ∀ {x y : ℝ} {z : ℂ}, y = x → Lands c x z → Lands c y z := fun h hl => tendsto_dynRay_add_int 0 (by rw [h]; simp) hl
  have step : ∀ {v w : ℂ} {m : ℕ}, (fc c)^[m] v = q → fc c w = v → (fc c)^[m + 1] w = q := fun h1 h2 => by
    rw [Function.iterate_succ_apply, h2, h1]
  obtain ⟨v₅, a₅, b₅, f₅⟩ := T.pull (a := 17 / 126) (b := 73 / 126) (v := q) (N := 1) (p := 6) (by norm_num) (by norm_num)
    ⟨17, by norm_num⟩ ⟨73, by norm_num⟩ 1 (by norm_num) (by norm_num) (ze (by norm_num) Q.l₂)
    (tendsto_dynRay_add_int 1 (by norm_num) Q.l₁) (T.ne_c_of_falls Q (m := 0) rfl)
  have g₅ := step (m := 0) rfl f₅
  obtain ⟨v₄, a₄, b₄, f₄⟩ := T.pull (a := 73 / 252) (b := 143 / 252) (v := v₅) (N := 2) (p := 6) (by norm_num) (by norm_num)
    ⟨73, by norm_num⟩ ⟨143, by norm_num⟩ 1 (by norm_num) (by norm_num) (ze (by norm_num) b₅)
    (tendsto_dynRay_add_int 1 (by norm_num) a₅) (T.ne_c_of_falls Q g₅)
  have g₄ := step g₅ f₄
  obtain ⟨v₃, a₃, b₃, f₃⟩ := T.pull (a := 73 / 504) (b := 143 / 504) (v := v₄) (N := 3) (p := 6) (by norm_num) (by norm_num)
    ⟨73, by norm_num⟩ ⟨143, by norm_num⟩ 1 (by norm_num) (by norm_num) (ze (by norm_num) a₄) (ze (by norm_num) b₄)
    (T.ne_c_of_falls Q g₄)
  have g₃ := step g₄ f₃
  obtain ⟨v₂, a₂, b₂, f₂⟩ := T.pull (a := 647 / 1008) (b := 1081 / 1008) (v := v₃) (N := 4) (p := 6) (by norm_num) (by norm_num)
    ⟨647, by norm_num⟩ ⟨1081, by norm_num⟩ 2 (by norm_num) (by norm_num) (tendsto_dynRay_add_int 1 (by norm_num) b₃)
    (tendsto_dynRay_add_int 2 (by norm_num) a₃) (T.ne_c_of_falls Q g₃)
  have g₂ := step g₃ f₂
  obtain ⟨v₁, a₁, b₁, f₁⟩ := T.pull (a := 647 / 2016) (b := 1081 / 2016) (v := v₂) (N := 5) (p := 6) (by norm_num) (by norm_num)
    ⟨647, by norm_num⟩ ⟨1081, by norm_num⟩ 1 (by norm_num) (by norm_num) (ze (by norm_num) a₂) (ze (by norm_num) b₂)
    (T.ne_c_of_falls Q g₂)
  have g₁ := step g₂ f₁
  obtain ⟨t₀, a₀, b₀, f₀⟩ := T.pull (a := 647 / 4032) (b := 1081 / 4032) (v := v₁) (N := 6) (p := 6) (by norm_num) (by norm_num)
    ⟨647, by norm_num⟩ ⟨1081, by norm_num⟩ 1 (by norm_num) (by norm_num) (ze (by norm_num) a₁) (ze (by norm_num) b₁)
    (T.ne_c_of_falls Q g₁)
  have g₀ := step g₁ f₀
  obtain ⟨u₂, a₂', b₂', f₂'⟩ := T.pull (a := 5113 / 8064) (b := 8711 / 8064) (v := t₀) (N := 7) (p := 6) (by norm_num) (by norm_num)
    ⟨5113, by norm_num⟩ ⟨8711, by norm_num⟩ 2 (by norm_num) (by norm_num) (tendsto_dynRay_add_int 1 (by norm_num) b₀)
    (tendsto_dynRay_add_int 2 (by norm_num) a₀) (T.ne_c_of_falls Q g₀)
  have k₂ := step g₀ f₂'
  obtain ⟨u₁, a₁', b₁', f₁'⟩ := T.pull (a := 5113 / 16128) (b := 8711 / 16128) (v := u₂) (N := 8) (p := 6) (by norm_num) (by norm_num)
    ⟨5113, by norm_num⟩ ⟨8711, by norm_num⟩ 1 (by norm_num) (by norm_num) (ze (by norm_num) a₂') (ze (by norm_num) b₂')
    (T.ne_c_of_falls Q k₂)
  have k₁ := step k₂ f₁'
  obtain ⟨t₁, a₀', b₀', f₀'⟩ := T.pull (a := 5113 / 32256) (b := 8711 / 32256) (v := u₁) (N := 9) (p := 6) (by norm_num) (by norm_num)
    ⟨5113, by norm_num⟩ ⟨8711, by norm_num⟩ 1 (by norm_num) (by norm_num) (ze (by norm_num) a₁') (ze (by norm_num) b₁')
    (T.ne_c_of_falls Q k₁)
  have k₀ := step k₁ f₀'
  -- `v₅ = -f²(q)`, while `f⁵(q) = f⁸(q) = f²(q)`
  have hv₅ : v₅ = -(fc c)^[2] q :=
    tendsto_nhds_unique a₅ (tendsto_dynRay_add_int (-1) (by norm_num) (Lands.neg T.mem (Q.l₁.iterate T.mem 2) 0))
  have h5 : (fc c)^[5] t₀ = v₅ := by
    show fc c (fc c (fc c (fc c (fc c t₀)))) = v₅
    rw [f₀, f₁, f₂, f₃, f₄]
  have h8 : (fc c)^[8] t₁ = v₅ := by
    rw [show 8 = 5 + 3 by norm_num, Function.iterate_add_apply]
    rw [show (fc c)^[3] t₁ = t₀ by show fc c (fc c (fc c t₁)) = t₀; rw [f₀', f₁', f₂'], h5]
  have hq2 : (fc c)^[2] q ≠ 0 := T.ne_zero_of_falls Q Q.fix (by norm_num)
  have q5 : (fc c)^[5] q = (fc c)^[2] q := by rw [show 5 = 2 + 3 by norm_num, Function.iterate_add_apply, Q.fix]
  have q8 : (fc c)^[8] q = (fc c)^[2] q := by rw [show 8 = 5 + 3 by norm_num, Function.iterate_add_apply, Q.fix, q5]
  refine ⟨t₀, t₁, a₀, b₀, g₀, fun e => hq2 ?_, a₀', b₀', k₀, fun e => hq2 ?_⟩
  · rw [e, q5, hv₅] at h5; exact self_eq_neg.1 h5
  · rw [e, q8, hv₅] at h8; exact self_eq_neg.1 h8

end Q

/-- The marked rays `1/7` at `α` and `10/63` at `q`. -/
def etaX1 (i : ℕ) : ℝ := if i = 0 then 1 / 7 else 10 / 63

lemma etaX1_zero : etaX1 0 = 1 / 7 := by simp [etaX1]
lemma etaX1_one : etaX1 1 = 10 / 63 := by simp [etaX1]

/-- **The pairs of the star at `α` land together.** The pair `A_1` lands at the critical point. -/
theorem exists_star (T : TipX1 c α) : ∃ u v w : ℕ → ℂ, StarData c (psiU c) u v w α := by
  have hc := T.mem
  have hα := T.sev
  have hA : ∀ k, ∃ u : ℂ, (Lands c (4 / 7 + 4 * starE k) u ∧ Lands c (8 / 7 - 4 * starE k) u) ∧ (1 ≤ k → ∃ j, (fc c)^[j] u = 0) := by
    intro k
    induction k with
    | zero =>
      rw [starE_zero]
      exact ⟨-α, ⟨tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc hα.land₁ 0),
        tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc hα.land₄ 0)⟩, fun h => absurd h (by norm_num)⟩
    | succ k ih =>
      obtain ⟨u, ⟨hu₁, hu₂⟩, hj⟩ := ih
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have e : starE (0 + 1) = 1 / 448 := by rw [starE_succ, starE_zero]; norm_num
        rw [e]
        exact ⟨0, ⟨T.lands_zero (N := 4) (p := 3) (by norm_num) ⟨65, by norm_num⟩ (tendsto_dynRay_add_int 1 (by norm_num) T.l₁),
          T.lands_zero (N := 4) (p := 3) (by norm_num) ⟨127, by norm_num⟩ (tendsto_dynRay_add_int 2 (by norm_num) T.l₂)⟩, fun _ => ⟨0, rfl⟩⟩
      obtain ⟨-, w, hw₁, hw₂⟩ := star_land_BC hc T.side hu₁ hu₂
      obtain ⟨j, hj⟩ := hj hk
      have h0 := starE_pos k
      have e := starE_succ k
      have hlt : starE k < 1 / 56 := by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hk
        rw [zero_add, starE_succ]; linarith [starE_le i, starE_pos i]
      have hw2 : (fc c)^[j + 2] w = 0 := by
        have h1 : (fc c)^[2] w = u := tendsto_nhds_unique (Lands.iterate hc hw₁ 2) (tendsto_dynRay_add_int 0 (by push_cast; ring) hu₁)
        rw [Function.iterate_add_apply, h1, hj]
      obtain ⟨f1, f2⟩ := falls_star (k + 1)
      obtain ⟨m₁, hm₁⟩ := f1.of_half.period
      obtain ⟨m₂, hm₂⟩ := f2.of_half.period
      obtain ⟨u', hu₁', hu₂', hfu⟩ := T.pull (a := 8 / 7 - 4 * starE (k + 1) - 1) (b := 4 / 7 + 4 * starE (k + 1)) (v := w) (by linarith)
        (N := 3 * (k + 1) + 1) (p := 3) (by norm_num) ⟨m₂ - 7 * 2 ^ (3 * (k + 1) + 1), by push_cast; linear_combination hm₂⟩ ⟨m₁, hm₁⟩ 1
        (by push_cast; linarith) (by push_cast; linarith) (tendsto_dynRay_add_int 0 (by rw [e]; push_cast; ring) hw₂)
        (tendsto_dynRay_add_int 1 (by rw [e]; push_cast; ring) hw₁) fun e => T.critical_ne _ (e ▸ hw2)
      exact ⟨u', ⟨hu₂', tendsto_dynRay_add_int 1 (by push_cast; ring) hu₁'⟩, fun _ => ⟨j + 2 + 1, by
        rw [Function.iterate_succ_apply, hfu, hw2]⟩⟩
  choose u hu _ using hA
  choose v hv₁ hv₂ using fun k => (star_land_BC hc T.side (hu k).1 (hu k).2).1
  choose w hw₁ hw₂ using fun k => (star_land_BC hc T.side (hu k).1 (hu k).2).2
  exact ⟨u, v, w, ⟨isInvBottcher_psiU hc, hc, fun k => tendsto_extRay_of_dynRay (hu k).1, fun k => tendsto_extRay_of_dynRay (hu k).2,
    fun k => tendsto_extRay_of_dynRay (hv₁ k), fun k => tendsto_extRay_of_dynRay (hv₂ k),
    fun k => tendsto_extRay_of_dynRay (hw₁ k), fun k => tendsto_extRay_of_dynRay (hw₂ k),
    tendsto_extRay_of_dynRay hα.land₁, tendsto_extRay_of_dynRay hα.land₂, tendsto_extRay_of_dynRay hα.land₄, hα.fixed, hα.ne_zero⟩⟩

section Good

variable (T : TipX1 c α) (Q : CycleX1 c q)
include T Q

lemma marked : Marked c 6 2 etaX1 := by
  have h0 : lp c (etaX1 0) = α := by rw [etaX1_zero]; exact Lands.lp_eq T.sev.land₁
  have h1 : lp c (etaX1 1) = q := by rw [etaX1_one]; exact Q.l₁.lp_eq
  refine ⟨by norm_num, T.mem, fun i hi => ?_, fun i hi => ?_⟩
  · interval_cases i
    · exact ⟨9, by rw [etaX1_zero]; norm_num⟩
    · exact ⟨10, by rw [etaX1_one]; norm_num⟩
  · interval_cases i
    · obtain ⟨z, hz, -, hr⟩ := T.marked_ray (ϑ := 1 / 7) (m := 9) (by norm_num)
      rw [h0, tendsto_nhds_unique T.sev.land₁ hz]; exact hr
    · rw [h1]; exact Q.rep

/-- **`q` has cells in every neighbourhood.** -/
theorem trivialFibre_q : TrivialFibre c 6 2 etaX1 1 := by
  classical
  have hc := T.mem
  have hψ := isInvBottcher_psiU hc
  have M := T.marked Q
  have h1 : lp c (etaX1 1) = q := by rw [etaX1_one]; exact Q.l₁.lp_eq
  obtain ⟨d, d₁, d₂, hd⟩ := T.exists_outer
  obtain ⟨hVo, hUo, hUc, hVU, hinj, himg, hcrit⟩ := T.strip_domain d₁ d₂ hd
  obtain ⟨t₀, t₁, a₀, b₀, g₀, n₀, a₁, b₁, g₁, n₁⟩ := T.exists_pairs_q Q
  have a₁' : Lands c (37369 / 32256) t₁ := tendsto_dynRay_add_int 1 (by norm_num) a₁
  have l73 : Lands c (73 / 63) q := tendsto_dynRay_add_int 1 (by norm_num) Q.l₁
  have hqd : q ≠ d := fun e => T.ne_zero_of_falls Q (m := 3) Q.fix (j := 2) (by norm_num) (by rw [e]; exact hd)
  have hq : q ∈ sideSet c (71 / 448) (121 / 448) d :=
    hψ.ptSide_of_landing (by norm_num) (tendsto_extRay_of_dynRay d₁) (by norm_num) (by norm_num) (tendsto_extRay_of_dynRay Q.l₁) hqd
  set D₁ : PairData := ⟨10 / 63, 647 / 4032, 1081 / 4032, 17 / 63, 6, 1⟩ with hD₁
  set D₂ : PairData := ⟨17 / 63, 8711 / 32256, 37369 / 32256, 73 / 63, 9, 1⟩ with hD₂
  have p₁ : lp c D₁.A = t₀ := a₀.lp_eq
  have p₂ : lp c D₂.A = t₁ := b₁.lp_eq
  have all : ∀ {P : PairData → Prop}, P D₁ → P D₂ → ∀ d ∈ ({D₁, D₂} : Finset PairData), P d := by
    intro P h1 h2 d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact h1
    · exact h2
  have key : ∀ {x y x' y' : ℝ} {m : ℤ} (i j : ℤ), x + m < y' → x' < y + m → y' - x ≤ i → (j : ℝ) ≤ x' - y → j < m ∧ m < i := by
    intro x y x' y' m i j h1 h2 h3 h4
    exact ⟨(Int.cast_lt (R := ℝ)).1 (by linarith), (Int.cast_lt (R := ℝ)).1 (by linarith)⟩
  have C : Cell c 6 2 (fun i => lp c (etaX1 i)) (lp c (etaX1 1)) {D₁, D₂} := by
    refine ⟨⟨D₁, by simp⟩, all ?_ ?_, all (all ?_ ?_) (all ?_ ?_), ?_, ?_, all ?_ ?_, all ?_ ?_, all ?_ ?_⟩
    · exact ⟨by norm_num [hD₁], by norm_num [hD₁], by norm_num [hD₁], by norm_num [hD₁], ⟨10, by norm_num [hD₁]⟩, ⟨17, by norm_num [hD₁]⟩,
        ⟨647, by norm_num [hD₁]⟩, ⟨1081, by norm_num [hD₁]⟩⟩
    · exact ⟨by norm_num [hD₂], by norm_num [hD₂], by norm_num [hD₂], by norm_num [hD₂], ⟨17, by norm_num [hD₂]⟩, ⟨73, by norm_num [hD₂]⟩,
        ⟨8711, by norm_num [hD₂]⟩, ⟨37369, by norm_num [hD₂]⟩⟩
    · intro m m1 m2
      simp only [hD₁] at m1 m2
      obtain ⟨q1, q2⟩ := key 1 (-1) m1 m2 (by push_cast; norm_num) (by push_cast; norm_num)
      exact ⟨rfl, by omega⟩
    · intro m m1 m2
      simp only [hD₁, hD₂] at m1 m2
      obtain ⟨q1, q2⟩ := key 1 0 m1 m2 (by push_cast; norm_num) (by push_cast; norm_num); omega
    · intro m m1 m2
      simp only [hD₁, hD₂] at m1 m2
      obtain ⟨q1, q2⟩ := key 0 (-1) m1 m2 (by push_cast; norm_num) (by push_cast; norm_num); omega
    · intro m m1 m2
      simp only [hD₂] at m1 m2
      obtain ⟨q1, q2⟩ := key 1 (-1) m1 m2 (by push_cast; norm_num) (by push_cast; norm_num)
      exact ⟨rfl, by omega⟩
    · rw [h1]; exact all Q.l₁ Q.l₂
    · rw [h1]; exact all Q.l₂ l73
    · rw [p₁]; exact ⟨a₀, b₀⟩
    · rw [p₂]; exact ⟨b₁, a₁'⟩
    · rw [p₁, h1]; exact n₀
    · rw [p₂, h1]; exact n₁
    · rw [p₁]; exact ⟨by norm_num [hD₁], g₀.trans h1.symm, T.deriv_ne_of_falls Q g₀⟩
    · rw [p₂]; exact ⟨by norm_num [hD₂], g₁.trans h1.symm, T.deriv_ne_of_falls Q g₁⟩
  refine TrivialFibre.of_cell (M := 3) M (by norm_num) (by norm_num) C hVo hUo hUc hVU hinj himg hcrit
    (by rw [h1]; exact ⟨hq, by rw [mem_preimage, Q.fix]; exact hq⟩) (by rw [h1]; exact Q.fix) fun x hx => ?_
  obtain ⟨hxK, hx⟩ := mem_regionK.1 hx
  have x₁ := hx D₁ (by simp)
  have x₂ := hx D₂ (by simp)
  rw [p₁] at x₁
  rw [p₂] at x₂
  constructor
  · exact hψ.opposite_of_not_side hc (a := 9 / 56) (b := 15 / 56) (by norm_num [hD₁]) (by norm_num) (by norm_num [hD₁])
      (by norm_num [hD₁]) (tendsto_extRay_of_dynRay T.l₁) (tendsto_extRay_of_dynRay T.l₂) (tendsto_extRay_of_dynRay a₀)
      (tendsto_extRay_of_dynRay b₀) (T.ne_c_of_falls Q g₀) hxK x₁
  · have h := hψ.opposite_of_not_side hc (a := 121 / 448) (b := 71 / 448 + 1) (by norm_num [hD₂]) (by norm_num) (by norm_num [hD₂])
      (by norm_num [hD₂]) (tendsto_extRay_of_dynRay d₂) (tendsto_extRay_of_dynRay d₁.add_one) (tendsto_extRay_of_dynRay b₁)
      (tendsto_extRay_of_dynRay a₁') (fun e => T.ne_zero_of_falls Q g₁ (j := 2) (by norm_num) (by rw [e]; exact hd)) hxK x₂
    have := PtSide.add_int h (-1)
    show PtSide (psiU c) (71 / 448) (121 / 448) d x
    convert this using 1 <;> push_cast <;> ring

/-- **`α` has cells in every neighbourhood.** -/
theorem trivialFibre_alpha : TrivialFibre c 6 2 etaX1 0 := by
  classical
  have hc := T.mem
  have hψ := isInvBottcher_psiU hc
  have hα := T.sev
  have M := T.marked Q
  have h0 : lp c (etaX1 0) = α := by rw [etaX1_zero]; exact Lands.lp_eq hα.land₁
  have h1 : lp c (etaX1 1) = q := by rw [etaX1_one]; exact Q.l₁.lp_eq
  obtain ⟨u, v, w, D⟩ := T.exists_star
  obtain ⟨hVo, hUo, hVU, hinj, himg, hcrit⟩ := D.star_domain
  have hz := starE_zero
  have hqα := T.q_ne_alpha Q
  have b₁ : Lands c (20 / 63) (fc c q) := tendsto_dynRay_add_int 0 (by norm_num) (tendsto_dynRay_double hc Q.l₁)
  have b₂ : Lands c (34 / 63) (fc c q) := tendsto_dynRay_add_int 0 (by norm_num) (tendsto_dynRay_double hc Q.l₂)
  have a₁ : Lands c (40 / 63) (fc c (fc c q)) := tendsto_dynRay_add_int 0 (by norm_num) (tendsto_dynRay_double hc b₁)
  have a₂ : Lands c (68 / 63) (fc c (fc c q)) := tendsto_dynRay_add_int 0 (by norm_num) (tendsto_dynRay_double hc b₂)
  have hq3 : fc c (fc c (fc c q)) = q := Q.fix
  have n₂ : fc c (fc c q) ≠ α := fun e => hqα (by rw [← hq3, e, hα.fixed])
  have n₁ : fc c q ≠ α := fun e => n₂ (by rw [e, hα.fixed])
  have m₂ : fc c (fc c q) ≠ u 0 := fun e => hqα (by rw [← hq3, e, D.u_zero, fc_neg, hα.fixed])
  have m₁ : fc c q ≠ v 0 := fun e => m₂ (by rw [e, D.fc_v])
  have m₀ : q ≠ w 0 := fun e => m₁ (by rw [e, D.fc_w])
  set DC : PairData := ⟨1 / 7, 10 / 63, 17 / 63, 2 / 7, 0, 1⟩ with hDC
  set DB : PairData := ⟨2 / 7, 20 / 63, 34 / 63, 4 / 7, 2, 1⟩ with hDB
  set DA : PairData := ⟨4 / 7, 40 / 63, 68 / 63, 8 / 7, 1, 1⟩ with hDA
  have pC : lp c DC.A = q := Q.l₁.lp_eq
  have pB : lp c DB.A = fc c q := b₁.lp_eq
  have pA : lp c DA.A = fc c (fc c q) := a₁.lp_eq
  have all : ∀ {P : PairData → Prop}, P DA → P DB → P DC → ∀ d ∈ ({DA, DB, DC} : Finset PairData), P d := by
    intro P h1 h2 h3 d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have key : ∀ {x y x' y' : ℝ} {m : ℤ} (i j : ℤ), x + m < y' → x' < y + m → y' - x ≤ i → (j : ℝ) ≤ x' - y → j < m ∧ m < i := by
    intro x y x' y' m i j h1 h2 h3 h4
    exact ⟨(Int.cast_lt (R := ℝ)).1 (by linarith), (Int.cast_lt (R := ℝ)).1 (by linarith)⟩
  have l₈ : Lands c (8 / 7) α := tendsto_dynRay_add_int 1 (by norm_num) hα.land₁
  have C : Cell c 6 2 (fun i => lp c (etaX1 i)) (lp c (etaX1 0)) {DA, DB, DC} := by
    refine ⟨⟨DA, by simp⟩, all ?_ ?_ ?_, ?_, ?_, ?_, all ?_ ?_ ?_, all ?_ ?_ ?_, all ?_ ?_ ?_⟩
    · exact ⟨by norm_num [hDA], by norm_num [hDA], by norm_num [hDA], by norm_num [hDA], ⟨36, by norm_num [hDA]⟩, ⟨72, by norm_num [hDA]⟩,
        ⟨80, by norm_num [hDA]⟩, ⟨136, by norm_num [hDA]⟩⟩
    · exact ⟨by norm_num [hDB], by norm_num [hDB], by norm_num [hDB], by norm_num [hDB], ⟨18, by norm_num [hDB]⟩, ⟨36, by norm_num [hDB]⟩,
        ⟨80, by norm_num [hDB]⟩, ⟨136, by norm_num [hDB]⟩⟩
    · exact ⟨by norm_num [hDC], by norm_num [hDC], by norm_num [hDC], by norm_num [hDC], ⟨9, by norm_num [hDC]⟩, ⟨18, by norm_num [hDC]⟩,
        ⟨10, by norm_num [hDC]⟩, ⟨17, by norm_num [hDC]⟩⟩
    · refine all (all ?_ ?_ ?_) (all ?_ ?_ ?_) (all ?_ ?_ ?_) <;> intro m m1 m2 <;> simp only [hDA, hDB, hDC] at m1 m2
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
    · rw [h0]; exact all hα.land₄ hα.land₂ hα.land₁
    · rw [h0]; exact all l₈ hα.land₄ hα.land₂
    · rw [pA]; exact ⟨a₁, a₂⟩
    · rw [pB]; exact ⟨b₁, b₂⟩
    · rw [pC]; exact ⟨Q.l₁, Q.l₂⟩
    · rw [pA, h0]; exact n₂
    · rw [pB, h0]; exact n₁
    · rw [pC, h0]; exact hqα
    · rw [pA]; exact ⟨by norm_num [hDA], hq3.trans h1.symm, T.deriv_ne_of_falls Q (m := 1) hq3⟩
    · rw [pB]; exact ⟨by norm_num [hDB], hq3.trans h1.symm, T.deriv_ne_of_falls Q (m := 2) hq3⟩
    · rw [pC]; exact ⟨by norm_num [hDC], h1.symm, T.deriv_ne_of_falls Q (m := 0) rfl⟩
  refine TrivialFibre.of_cell (M := 1) M (by norm_num) (by norm_num) C hVo hUo D.isPreconnected_star hVU
    (by rwa [Function.iterate_one]) (by rwa [Function.iterate_one]) (by rwa [Function.iterate_one]) (by rw [h0]; exact D.alpha_starS)
    (by rw [h0]; exact hα.fixed) fun x hx => ?_
  obtain ⟨hxK, hx⟩ := mem_regionK.1 hx
  have xA := hx DA (by simp)
  have xB := hx DB (by simp)
  have xC := hx DC (by simp)
  rw [pA] at xA
  rw [pB] at xB
  rw [pC] at xC
  refine ⟨?_, ?_, ?_⟩
  · exact hψ.opposite_of_not_side hc (by norm_num [hDA, hz]) (by norm_num [hz]) (by norm_num [hDA, hz]) (by norm_num [hDA]) (D.a₁ 0) (D.a₂ 0)
      (tendsto_extRay_of_dynRay a₁) (tendsto_extRay_of_dynRay a₂) m₂ hxK xA
  · exact hψ.opposite_of_not_side hc (by norm_num [hDB, hz]) (by norm_num [hz]) (by norm_num [hDB, hz]) (by norm_num [hDB]) (D.b₁ 0) (D.b₂ 0)
      (tendsto_extRay_of_dynRay b₁) (tendsto_extRay_of_dynRay b₂) m₁ hxK xB
  · exact hψ.opposite_of_not_side hc (by norm_num [hDC, hz]) (by norm_num [hz]) (by norm_num [hDC, hz]) (by norm_num [hDC]) (D.c₁ 0) (D.c₂ 0)
      (tendsto_extRay_of_dynRay Q.l₁) (tendsto_extRay_of_dynRay Q.l₂) m₀ hxK xC

end Good

/-- **`x₁` is a good parameter.** -/
theorem goodParam (T : TipX1 c α) : GoodParam c := by
  obtain ⟨q, Q⟩ := T.cycle
  refine ⟨6, 2, etaX1, T.marked Q, fun i hi => ?_, 3, 0, by norm_num, ?_⟩
  · interval_cases i
    · exact T.trivialFibre_alpha Q
    · exact T.trivialFibre_q Q
  · rw [etaX1_zero, Lands.lp_eq T.sev.land₁]; exact T.iter₃

end TipX1

/-- The landing point `x₁` of the parameter rays `9/56`, `15/56` is the tip `TipX1`, if it is not the root `r₀` of the `1/3`-limb. -/
theorem tipX1_of_ne {r₀ x₁ : ℂ} (hr : 16 * r₀ ^ 2 + 4 * r₀ + 7 = 0) (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r₀))
    (h₂ : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r₀)) (l₁ : Tendsto (paraRay (9 / 56)) (𝓝[>] 1) (𝓝 x₁))
    (l₂ : Tendsto (paraRay (15 / 56)) (𝓝[>] 1) (𝓝 x₁)) (hne : x₁ ≠ r₀) : ∃ α, TipX1 x₁ α := by
  have hM := mem_mandelbrot_of_tendsto l₁
  obtain ⟨⟨α, hα⟩, hS⟩ := sideIn_sevenths_of_mem_wake hr h₁ h₂ hM
    (mem_wake_of_tendsto h₁ h₂ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ l₁ hne)
  exact ⟨α, hM, hα, hS,
    dynRay_lands_at_paraRay_landing (k := 3) (p := 3) (m := 9) (by norm_num) (by norm_num) l₁
      (tendsto_dynRay_add_int 1 (by norm_num) hα.land₂) hα.repelling₃,
    dynRay_lands_at_paraRay_landing (k := 3) (p := 3) (m := 15) (by norm_num) (by norm_num) l₂
      (tendsto_dynRay_add_int 2 (by norm_num) hα.land₁) hα.repelling₃⟩

end

end MLC.Quadratic
