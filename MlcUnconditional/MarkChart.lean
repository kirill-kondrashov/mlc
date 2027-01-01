import MlcUnconditional.DisjointClasses
import MlcUnconditional.TwoCharts

/-!
# The polar chart of a mark

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

* `Perp L M x y`: the perpendicular of two marks in any order, with the end `x` on `L`; `perpArc`.
* `toMark L`: the real Möbius map that takes `(0, ∞)` to the mark `L`; `norm_perp`: it takes a half circle around `0` to the perpendicular.
* `eventually_perp`: near a point of a perpendicular there are no points over the two perpendiculars but its own.
* **`polarChart_of_marks`**: two disjoint embedded perpendiculars from the mark `L`, over a hole, to marks `M`, `M'` that no deck transformation moves to `L`, have a `PolarChart` at `L`.
-/

open Set Metric Filter Topology Complex

namespace MLC.Waves

noncomputable section

/-- The perpendicular of two marks in any order. -/
structure Perp (L M : Seg) (x y : ℝ) : Prop where
  mem : x ∈ Ioo L.a L.b
  mem' : y ∈ Ioo M.a M.b
  harm : (x - L.a) * (y - L.b) + (x - L.b) * (y - L.a) = 0
  harm' : (x - M.a) * (y - M.b) + (x - M.b) * (y - M.a) = 0

variable {L M M' : Seg} {x y : ℝ} {Q : ℂ → ℂ}

lemma Perp.symm (h : Perp L M x y) : Perp M L y x := ⟨h.mem', h.mem, by linarith [h.harm'], by linarith [h.harm]⟩

/-- The arc. -/
def perpArc (L M : Seg) : Set ℂ := {z | ∃ x y, Perp L M x y ∧ z ∈ geod x y}

lemma geod_symm {s t : ℝ} : geod s t = geod t s := by ext z; simp only [geod, mem_ofPred_eq, mul_comm]

lemma perpArc_symm : perpArc L M = perpArc M L := by
  ext z; constructor <;> rintro ⟨x, y, h, hz⟩ <;> exact ⟨y, x, h.symm, geod_symm ▸ hz⟩

lemma Ortho.perp (h : Ortho L M x y) : Perp L M x y := ⟨h.mem, h.mem', h.harm, h.harm'⟩

lemma Perp.ortho (h : Perp L M x y) (hLM : L.Left M) : Ortho L M x y := ⟨hLM, h.mem, h.mem', h.harm, h.harm'⟩

lemma perpArc_eq (hLM : L.Left M) : perpArc L M = orthoArc L M := by
  ext z; constructor <;> rintro ⟨x, y, h, hz⟩
  · exact ⟨x, y, h.ortho hLM, hz⟩
  · exact ⟨x, y, h.perp, hz⟩

lemma perpArc_subset : perpArc L M ⊆ upper := fun _ ⟨_, _, _, h⟩ => h.1

/-- The map that takes the half line `(0, ∞)` to the mark. -/
def toMark (L : Seg) : Moebius := ⟨L.b / Real.sqrt (L.b - L.a), L.a / Real.sqrt (L.b - L.a), 1 / Real.sqrt (L.b - L.a), 1 / Real.sqrt (L.b - L.a), by
  have h : 0 < L.b - L.a := sub_pos.2 L.lt
  have h1 : Real.sqrt (L.b - L.a) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have h2 : Real.sqrt (L.b - L.a) ^ 2 = L.b - L.a := Real.sq_sqrt h.le
  field_simp; linarith⟩

lemma toMark_den (L : Seg) (t : ℝ) : (toMark L).den t = (t + 1) / Real.sqrt (L.b - L.a) := by simp only [toMark, Moebius.den]; ring

lemma toMark_den_ne {t : ℝ} (ht : t + 1 ≠ 0) : (toMark L).den t ≠ 0 := by
  rw [toMark_den]; exact div_ne_zero ht (Real.sqrt_pos.2 (sub_pos.2 L.lt)).ne'

lemma toMark_onLine {t : ℝ} (ht : t + 1 ≠ 0) : (toMark L).onLine t = (L.b * t + L.a) / (t + 1) := by
  have h1 : Real.sqrt (L.b - L.a) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 L.lt)).ne'
  rw [Moebius.onLine, toMark_den]; simp only [toMark]; field_simp

/-- The inverse in the plane. -/
lemma toMark_inv {z : ℂ} : (toMark L).inv.onPlane z = (z - L.a) / (L.b - z) := by
  have h1 : ((Real.sqrt (L.b - L.a) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (sub_pos.2 L.lt)).ne'
  simp only [Moebius.onPlane, Moebius.inv, toMark]; push_cast
  rw [← mul_div_mul_right (z - L.a) (L.b - z) (one_div_ne_zero h1)]
  congr 1 <;> ring

lemma toMark_right {z : ℂ} (hz : z ∈ upper) : (toMark L).onPlane ((toMark L).inv.onPlane z) = z := by
  have := Moebius.onPlane_inv (g := (toMark L).inv) (z := z) hz; rwa [Moebius.inv_inv] at this

/-- The radius of the perpendicular in the chart. -/
def markRadius (L : Seg) (x : ℝ) : ℝ := (x - L.a) / (L.b - x)

lemma markRadius_pos (hx : x ∈ Ioo L.a L.b) : 0 < markRadius L x := div_pos (sub_pos.2 hx.1) (sub_pos.2 hx.2)

/-- The ends of the perpendicular in the chart. -/
lemma Perp.ends (h : Perp L M x y) : (toMark L).den (markRadius L x) ≠ 0 ∧ (toMark L).onLine (markRadius L x) = x ∧ (toMark L).den (-markRadius L x) ≠ 0 ∧ (toMark L).onLine (-markRadius L x) = y := by
  obtain ⟨m1, m2⟩ := h.mem
  have hb : L.b - x ≠ 0 := (sub_pos.2 m2).ne'
  have hL := L.lt
  have hr := markRadius_pos h.mem
  have h1 : markRadius L x + 1 ≠ 0 := by linarith
  have e1 : markRadius L x * (L.b - x) = x - L.a := div_mul_cancel₀ _ hb
  -- `x` is not the midpoint
  have h2 : -markRadius L x + 1 ≠ 0 := by
    intro h0
    have h3 : markRadius L x = 1 := by linarith
    rw [h3, one_mul] at e1
    have h4 := h.harm
    rw [show x - L.b = -(x - L.a) by linarith] at h4
    have h5 : (x - L.a) * (L.a - L.b) = 0 := by linear_combination h4
    rcases mul_eq_zero.1 h5 with h6 | h6 <;> linarith
  refine ⟨toMark_den_ne h1, ?_, toMark_den_ne h2, ?_⟩
  · rw [toMark_onLine h1, div_eq_iff h1]; linear_combination e1
  · rw [toMark_onLine h2, div_eq_iff h2]
    refine mul_right_cancel₀ hb ?_
    linear_combination (y - L.b) * e1 + h.harm

/-- **The half circle in the chart is the perpendicular.** -/
lemma norm_perp (h : Perp L M x y) {v : ℂ} (hv : v ∈ upper) : ‖v‖ = markRadius L x ↔ (toMark L).onPlane v ∈ geod x y := by
  obtain ⟨d1, e1, d2, e2⟩ := h.ends
  have hr := markRadius_pos h.mem
  have key : v ∈ geod (markRadius L x) (-markRadius L x) ↔ ‖v‖ = markRadius L x := by
    have h1 : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
    constructor
    · rintro ⟨-, h2⟩
      exact (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 (by rw [h1]; linarith)
    · intro h2
      exact ⟨hv, by rw [h2] at h1; linarith⟩
  rw [← key]
  constructor
  · intro h1
    have := Moebius.map_geod (g := toMark L) h1 d1 d2
    rwa [e1, e2] at this
  · intro h1
    have h2 := Moebius.map_geod (g := (toMark L).inv) h1 (e1 ▸ Moebius.den_inv_ne d1) (e2 ▸ Moebius.den_inv_ne d2)
    have h3 : (toMark L).inv.onLine x = markRadius L x := by have := Moebius.onLine_inv d1; rwa [e1] at this
    have h4 : (toMark L).inv.onLine y = -markRadius L x := by have := Moebius.onLine_inv d2; rwa [e2] at this
    rwa [h3, h4, Moebius.onPlane_inv hv] at h2

/-- **Perpendiculars are isolated.** Near a point of the first arc there are no other points over the two arcs, if the ends of the arcs are over holes. -/
theorem eventually_perp (hQ : DifferentiableOn ℂ Q upper) (hd : ∀ v ∈ upper, deriv Q v ≠ 0) {x₁ y₁ x₂ y₂ : ℝ} (hi : InjOn Q (geod x₁ y₁)) (hdis : Disjoint (Q '' geod x₁ y₁) (Q '' geod x₂ y₂)) {w : ℂ} (hw : w ∈ geod x₁ y₁)
    (hends : ∀ e ∈ ({x₁, y₁, x₂, y₂} : Set ℝ), ∃ K : Set ℂ, e ∈ limitSet Q K ∧ 0 < infDist (Q w) K) : ∀ᶠ u in 𝓝 w, u ∈ upper → Q u ∈ Q '' geod x₁ y₁ ∪ Q '' geod x₂ y₂ → u ∈ geod x₁ y₁ := by
  have hwu : w ∈ upper := hw.1
  have hQc : ContinuousAt Q w := (hQ.differentiableAt (isOpen_upper.mem_nhds hwu)).continuousAt
  by_contra hno
  rw [Filter.not_eventually] at hno
  obtain ⟨u, hu, hu'⟩ := Filter.exists_seq_forall_of_frequently hno
  have hu1 : ∀ n, u n ∈ upper ∧ Q (u n) ∈ Q '' geod x₁ y₁ ∪ Q '' geod x₂ y₂ ∧ u n ∉ geod x₁ y₁ := fun n => by
    have := hu' n; push Not at this; exact this
  have hQu : Tendsto (fun n => Q (u n)) atTop (𝓝 (Q w)) := hQc.tendsto.comp hu
  -- points of the closed arcs over the same points
  set G : ℝ → ℝ → Set ℂ := fun s t => {z | 0 ≤ z.im ∧ (z.re - s) * (z.re - t) + z.im ^ 2 = 0} with hG
  have hGc : ∀ s t, IsCompact (G s t) := fun s t => by
    refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const continuous_im).inter (isClosed_eq (by fun_prop) continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (((s + t) / 2 : ℝ) : ℂ)) (r := |t - s| / 2)).subset fun z hz => ?_
    rw [mem_closedBall]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Complex.dist_eq, ← normSq_eq_norm_sq, normSq_apply]
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
    rw [div_pow, sq_abs]
    linarith [hz.2]
  have hreal : ∀ {s t : ℝ} {z : ℂ}, z ∈ G s t → z ∈ geod s t ∨ z = s ∨ z = t := by
    rintro s t z ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with h3 | h3
    · right
      rw [← h3] at h2
      have h4 : (z.re - s) * (z.re - t) = 0 := by linarith
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact .inl (Complex.ext (by simpa using sub_eq_zero.1 h5) (by simpa using h3.symm))
      · exact .inr (Complex.ext (by simpa using sub_eq_zero.1 h5) (by simpa using h3.symm))
    · exact .inl ⟨h3, h2⟩
  have hs : ∀ n, ∃ s, (s ∈ geod x₁ y₁ ∨ s ∈ geod x₂ y₂) ∧ Q s = Q (u n) := fun n => by
    rcases (hu1 n).2.1 with ⟨s, hs, e⟩ | ⟨s, hs, e⟩; exacts [⟨s, .inl hs, e⟩, ⟨s, .inr hs, e⟩]
  choose s hs hsQ using hs
  obtain ⟨s₀, hs₀, φ, hφ, hlim⟩ := ((hGc x₁ y₁).union (hGc x₂ y₂)).tendsto_subseq (x := s) fun n => (hs n).imp (fun h => ⟨h.1.le, h.2⟩) fun h => ⟨h.1.le, h.2⟩
  have hsu : ∀ n, s n ∈ upper := fun n => (hs n).elim (fun h => h.1) fun h => h.1
  have hQs : Tendsto (fun n => Q (s (φ n))) atTop (𝓝 (Q w)) := (hQu.comp hφ.tendsto_atTop).congr fun n => (hsQ _).symm
  -- the limit is not an end
  have hnoend : ∀ e ∈ ({x₁, y₁, x₂, y₂} : Set ℝ), s₀ ≠ (e : ℂ) := by
    intro e he h0
    obtain ⟨K, h1, h2⟩ := hends e he
    have h3 : Tendsto (fun n => s (φ n)) atTop (𝓝[upper] (e : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨h0 ▸ hlim, .of_forall fun n => hsu _⟩
    have h4 : Tendsto (fun n => infDist (Q (s (φ n))) K) atTop (𝓝 0) := (show Tendsto _ _ _ from h1).comp h3
    have h5 : Tendsto (fun n => infDist (Q (s (φ n))) K) atTop (𝓝 (infDist (Q w) K)) := ((continuous_infDist_pt K).tendsto _).comp hQs
    exact h2.ne' (tendsto_nhds_unique h5 h4)
  have hs₀' : s₀ ∈ geod x₁ y₁ ∨ s₀ ∈ geod x₂ y₂ := by
    rcases hs₀ with h | h
    · rcases hreal h with h | h | h
      exacts [.inl h, absurd h (hnoend _ (by simp)), absurd h (hnoend _ (by simp))]
    · rcases hreal h with h | h | h
      exacts [.inr h, absurd h (hnoend _ (by simp)), absurd h (hnoend _ (by simp))]
  have hs₀u : s₀ ∈ upper := hs₀'.elim (fun h => h.1) fun h => h.1
  have hQ₀ : Q s₀ = Q w := tendsto_nhds_unique (((hQ.differentiableAt (isOpen_upper.mem_nhds hs₀u)).continuousAt.tendsto).comp hlim) hQs
  have hs₀1 : s₀ ∈ geod x₁ y₁ := hs₀'.resolve_right fun h => disjoint_left.1 hdis ⟨w, hw, rfl⟩ ⟨s₀, h, hQ₀⟩
  have hs₀w : s₀ = w := hi hs₀1 hw hQ₀
  -- the points are equal by local injectivity
  obtain ⟨O, hO, hinj⟩ := eventually_inj hQ hd hwu
  have h1 := (hu.comp hφ.tendsto_atTop).eventually hO
  have h2 := (hs₀w ▸ hlim : Tendsto (s ∘ φ) atTop (𝓝 w)).eventually hO
  -- infinitely many of the points `s` are on the first arc, as the second one is closed off
  have h3 : ∀ᶠ n in atTop, s (φ n) ∈ geod x₁ y₁ := by
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have h4 : ∃ᶠ n in atTop, s (φ n) ∈ G x₂ y₂ := hcon.mono fun n hn => by
      have h5 := (hs (φ n)).resolve_left hn; exact ⟨h5.1.le, h5.2⟩
    have h5 : w ∈ G x₂ y₂ := (hGc x₂ y₂).isClosed.mem_of_frequently_of_tendsto h4 (hs₀w ▸ hlim)
    exact disjoint_left.1 hdis ⟨w, hw, rfl⟩ ⟨w, ⟨hwu, h5.2⟩, rfl⟩
  obtain ⟨n, n1, n2, n3⟩ := (h1.and (h2.and h3)).exists
  have h4 : s (φ n) = u (φ n) := hinj n2 n1 (hsQ _)
  exact (hu1 (φ n)).2.2 (h4 ▸ n3)

/-- **A deck transformation that keeps the mark is a dilation in the chart.** -/
lemma dil_of_fix {g : Moebius} (hg : IsDeck Q g) (h : g.Fits L) (e : Moebius.seg h = L) : ∃ l, Dil (Q ∘ (toMark L).onPlane) l ∧ ∀ v ∈ upper, g.onPlane ((toMark L).onPlane v) = (toMark L).onPlane (l * v) := by
  have ha := h.ne (Moebius.left_mem L)
  have hb := h.ne (Moebius.right_mem L)
  have ea : g.onLine L.a = L.a := congrArg Seg.a e
  have eb : g.onLine L.b = L.b := congrArg Seg.b e
  set l := g.den L.b / g.den L.a with hl
  have hl0 : 0 < l := by
    have h1 := h.mul_pos (Moebius.right_mem L) (Moebius.left_mem L)
    have h2 : l = g.den L.b * g.den L.a / g.den L.a ^ 2 := by rw [hl]; field_simp
    rw [h2]; positivity
  have key : ∀ v ∈ upper, g.onPlane ((toMark L).onPlane v) = (toMark L).onPlane (l * v) := by
    intro v hv
    set w := (toMark L).onPlane v with hw
    have hwu : w ∈ upper := Moebius.onPlane_im hv
    have hgw : g.onPlane w ∈ upper := Moebius.onPlane_im hwu
    have hvw : v = (w - L.a) / (L.b - w) := by rw [← toMark_inv, hw, Moebius.onPlane_inv hv]
    -- compare the inverse images
    have h1 : (toMark L).inv.onPlane (g.onPlane w) = l * v := by
      have s1 : g.onPlane w - (g.onLine L.a : ℂ) = (w - L.a) / ((g.r * w + g.s) * (g.den L.a : ℂ)) := Moebius.onPlane_sub hwu ha
      have s2 : g.onPlane w - (g.onLine L.b : ℂ) = (w - L.b) / ((g.r * w + g.s) * (g.den L.b : ℂ)) := Moebius.onPlane_sub hwu hb
      rw [ea] at s1
      rw [eb] at s2
      have hJ : (g.r : ℂ) * w + g.s ≠ 0 := Moebius.den_ne hwu
      have hac : (g.den L.a : ℂ) ≠ 0 := by exact_mod_cast ha
      have hbc : (g.den L.b : ℂ) ≠ 0 := by exact_mod_cast hb
      have hbw : (L.b : ℂ) - w ≠ 0 := fun h0 => by
        have h2 := congrArg im h0
        have h3 : 0 < w.im := hwu
        simp at h2; linarith
      have s3 : (L.b : ℂ) - g.onPlane w = (L.b - w) / ((g.r * w + g.s) * g.den L.b) := by rw [← neg_sub, s2]; ring
      have hJ' : w * g.r + g.s ≠ 0 := by rwa [mul_comm]
      rw [toMark_inv, s1, s3, hvw, hl]; push_cast
      field_simp
      try exact mul_div_cancel_right₀ _ hJ'
    rw [← h1, toMark_right hgw]
  refine ⟨l, ⟨hl0, fun v hv => ?_⟩, key⟩
  rw [Function.comp_apply, Function.comp_apply, ← key v hv, hg _ (Moebius.onPlane_im hv)]

/-- **Landing.** If a moved perpendicular meets a geodesic with both ends in the mark `N`, then one of its marks is moved onto `N`. -/
lemma lands {𝓛 : Set Seg} {g : Moebius} (hk : Keeps g 𝓛) {N : Seg} (hL : L ∈ 𝓛) (hM : M ∈ 𝓛) (hN : N ∈ 𝓛) (hLM : L.Left M ∨ M.Left L) (hp : Perp L M x y) {s t : ℝ} (hs : s ∈ Icc N.a N.b) (ht : t ∈ Icc N.a N.b) (hst : s < t) {z : ℂ} (hz : z ∈ geod x y) (hw : g.onPlane z ∈ geod s t) :
    (∃ h : g.Fits L, Moebius.seg h = N) ∨ ∃ h : g.Fits M, Moebius.seg h = N := by
  have key : ∀ {A B : Seg} {a b : ℝ}, A ∈ 𝓛 → B ∈ 𝓛 → A.Left B → a ∈ Icc A.a A.b → b ∈ Icc B.a B.b → z ∈ geod a b → (∃ h : g.Fits A, Moebius.seg h = N) ∨ ∃ h : g.Fits B, Moebius.seg h = N := by
    intro A B a b hA hB hAB ha hb hz
    obtain ⟨κ, σ, C⟩ := exists_coordinate (L' := B) (M := N) (M' := N) hk hA hN hN hAB
    have na := C.first.ne ha
    have nb := C.first'.ne hb
    have ns := C.second.ne hs
    have nt := C.second.ne ht
    have g1 := Moebius.map_geod (g := κ) hz na nb
    have g2 := Moebius.map_geod (g := σ) hw ns nt
    rw [← C.plane z hz.1] at g2
    have h1 : σ.onLine s < σ.onLine t := lt_of_le_of_ne (C.second.mono hs ht hst.le) fun e => hst.ne (Moebius.onLine_inj ns nt e)
    have m1 := Moebius.seg_mem C.second hs
    have m2 := Moebius.seg_mem C.second ht
    have hab : κ.onLine a ≠ κ.onLine b := fun e => by
      have h0 : A.b < B.a := hAB
      linarith [Moebius.onLine_inj na nb e, ha.2, hb.1]
    -- one of the ends is in the image of `N`
    have h2 : κ.onLine a ∈ Icc (Moebius.seg C.second).a (Moebius.seg C.second).b ∨ κ.onLine b ∈ Icc (Moebius.seg C.second).a (Moebius.seg C.second).b := by
      rcases lt_or_gt_of_ne hab with h | h
      · rcases interleave_of_meet g1 g2 h h1 with ⟨i1, i2, i3⟩ | ⟨i1, i2, i3⟩ | ⟨i1, i2⟩
        · exact .inr ⟨m1.1.trans i2.le, i3.le.trans m2.2⟩
        · exact .inl ⟨m1.1.trans i1.le, i2.le.trans m2.2⟩
        · exact .inl (i1 ▸ m1)
      · rcases interleave_of_meet (geod_symm ▸ g1) g2 h h1 with ⟨i1, i2, i3⟩ | ⟨i1, i2, i3⟩ | ⟨i1, i2⟩
        · exact .inl ⟨m1.1.trans i2.le, i3.le.trans m2.2⟩
        · exact .inr ⟨m1.1.trans i1.le, i2.le.trans m2.2⟩
        · exact .inr (i1 ▸ m1)
    rcases h2 with h2 | h2
    · exact .inl (C.same hA hN C.first C.second ((C.apart hA hN C.first C.second).eq_of_mem h2 (Moebius.seg_mem C.first ha)))
    · exact .inr (C.same hB hN C.first' C.second ((C.apart hB hN C.first' C.second).eq_of_mem h2 (Moebius.seg_mem C.first' hb)))
  have hx := Ioo_subset_Icc_self hp.mem
  have hy := Ioo_subset_Icc_self hp.mem'
  rcases hLM with h | h
  · exact key hL hM h hx hy hz
  · exact (key hM hL h hy hx (geod_symm ▸ hz)).symm

/-- **The polar chart of a mark.** -/
theorem polarChart_of_marks {𝓛 : Set Seg} (hQ : MarkedCover Q 𝓛) (hd : ∀ v ∈ upper, deriv Q v ≠ 0) (hk : ∀ g : Moebius, IsDeck Q g → Keeps g 𝓛) (hL : L ∈ 𝓛) (hM : M ∈ 𝓛) (hM' : M' ∈ 𝓛) (hLM : L.Left M ∨ M.Left L) (hLM' : L.Left M' ∨ M'.Left L)
    (hno : ∀ g : Moebius, IsDeck Q g → ∀ h : g.Fits M, Moebius.seg h ≠ L) (hno' : ∀ g : Moebius, IsDeck Q g → ∀ h : g.Fits M', Moebius.seg h ≠ L) {x y x' y' : ℝ} (hp : Perp L M x y) (hp' : Perp L M' x' y')
    (hi : InjOn Q (geod x y)) (hi' : InjOn Q (geod x' y')) (hdis : Disjoint (Q '' geod x y) (Q '' geod x' y')) (hends : ∀ e ∈ ({x, y, x', y'} : Set ℝ), ∃ K : Set ℂ, e ∈ limitSet Q K ∧ ∀ w ∈ upper, 0 < infDist (Q w) K)
    (hstab : ∃ f : Moebius, IsDeck Q f ∧ (∃ v ∈ upper, f.onPlane v ≠ v) ∧ f.den L.a ≠ 0 ∧ f.onLine L.a = L.a) :
    PolarChart (Q ∘ (toMark L).onPlane) (Q '' geod x y) (Q '' geod x' y') (markRadius L x) (markRadius L x') := by
  set μ := toMark L with hμ
  have hμu : ∀ v ∈ upper, μ.onPlane v ∈ upper := fun v hv => Moebius.onPlane_im hv
  have hμd : ∀ v ∈ upper, HasDerivAt μ.onPlane (deriv μ.onPlane v) v ∧ deriv μ.onPlane v ≠ 0 := fun v hv => by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (μ.p * z + μ.q) / (μ.r * z + μ.s)) v := by fun_prop (disch := exact Moebius.den_ne hv)
    have h2 : DifferentiableAt ℂ μ.onPlane v := h1
    have h3 : DifferentiableAt ℂ (fun z : ℂ => (μ.inv.p * z + μ.inv.q) / (μ.inv.r * z + μ.inv.s)) (μ.onPlane v) := by fun_prop (disch := exact Moebius.den_ne (hμu v hv))
    have h4 : DifferentiableAt ℂ μ.inv.onPlane (μ.onPlane v) := h3
    refine ⟨h2.hasDerivAt, fun h0 => ?_⟩
    have h5 := h4.hasDerivAt.comp v h2.hasDerivAt
    rw [h0, mul_zero] at h5
    have h6 : HasDerivAt (μ.inv.onPlane ∘ μ.onPlane) 1 v := (hasDerivAt_id v).congr_of_eventuallyEq (by
      filter_upwards [isOpen_upper.mem_nhds hv] with u hu using Moebius.onPlane_inv hu)
    exact one_ne_zero (h6.unique h5)
  have hcomp : ∀ v ∈ upper, HasDerivAt (Q ∘ μ.onPlane) (deriv Q (μ.onPlane v) * deriv μ.onPlane v) v := fun v hv =>
    ((hQ.holo.differentiableAt (isOpen_upper.mem_nhds (hμu v hv))).hasDerivAt).comp v (hμd v hv).1
  -- the points of the right quadrant are on geodesics with ends in the mark
  have hquad : ∀ v ∈ upper, 0 < v.re → ∃ s ∈ Icc L.a L.b, ∃ t ∈ Icc L.a L.b, s < t ∧ μ.onPlane v ∈ geod s t := by
    intro v hv hvr
    have hvi : 0 < v.im := hv
    set c := (v.re ^ 2 + v.im ^ 2) / v.re with hc
    have hc1 : c * v.re = v.re ^ 2 + v.im ^ 2 := div_mul_cancel₀ _ hvr.ne'
    have hc0 : 0 < c := by positivity
    set d := Real.sqrt (c ^ 2 - c * v.re) with hdd
    have hin : 0 < c ^ 2 - c * v.re := by
      have h1 : v.re < c := by rw [hc, lt_div_iff₀ hvr]; nlinarith
      nlinarith
    have hd0 : 0 < d := Real.sqrt_pos.2 hin
    have hd2 : d ^ 2 = c ^ 2 - c * v.re := Real.sq_sqrt hin.le
    have hdc : d < c := lt_of_pow_lt_pow_left₀ 2 hc0.le (by rw [hd2]; nlinarith)
    have hgeo : v ∈ geod (c - d) (c + d) := ⟨hv, by nlinarith⟩
    have hon : ∀ {t : ℝ}, 0 < t → μ.den t ≠ 0 ∧ μ.onLine t ∈ Icc L.a L.b := fun {t} ht => by
      have h1 : t + 1 ≠ 0 := by linarith
      refine ⟨toMark_den_ne h1, ?_⟩
      rw [hμ, toMark_onLine h1]
      have hL' := L.lt
      constructor
      · rw [le_div_iff₀ (by linarith)]; nlinarith
      · rw [div_le_iff₀ (by linarith)]; nlinarith
    obtain ⟨a1, a2⟩ := hon (show 0 < c - d by linarith)
    obtain ⟨b1, b2⟩ := hon (show 0 < c + d by linarith)
    have h1 := Moebius.map_geod (g := μ) hgeo a1 b1
    have hne : μ.onLine (c - d) ≠ μ.onLine (c + d) := fun e => by have := Moebius.onLine_inj a1 b1 e; linarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, a2, _, b2, h, h1⟩
    · exact ⟨_, b2, _, a2, h, geod_symm ▸ h1⟩
  -- landing
  have hland : ∀ {N : Seg} {a b : ℝ}, N ∈ 𝓛 → (L.Left N ∨ N.Left L) → (∀ g : Moebius, IsDeck Q g → ∀ h : g.Fits N, Moebius.seg h ≠ L) → Perp L N a b → ∀ v ∈ upper, 0 < v.re → (Q ∘ μ.onPlane) v ∈ Q '' geod a b → ∃ l, Dil (Q ∘ μ.onPlane) l ∧ ‖v‖ = l * markRadius L a := by
    rintro N a b hN hLN hnoN hab v hv hvr ⟨w, hw, e⟩
    obtain ⟨s, hs, t, ht, hst, hz⟩ := hquad v hv hvr
    obtain ⟨g, g1, -, g3, -⟩ := hQ.deck w hw.1 _ (hμu v hv) e
    rcases lands (hk g g3) hL hN hL hLN hab hs ht hst hw (g1 ▸ hz) with ⟨h, hh⟩ | ⟨h, hh⟩
    · obtain ⟨l, hl, hl'⟩ := dil_of_fix g3 h hh
      set w' := μ.inv.onPlane w with hw'
      have hw'u : w' ∈ upper := Moebius.onPlane_im hw.1
      have hμw : μ.onPlane w' = w := toMark_right hw.1
      have h1 := hl' w' hw'u
      rw [← hμ, hμw, g1] at h1
      have h2 : v = l * w' := by
        have h3 := congrArg μ.inv.onPlane h1
        rwa [Moebius.onPlane_inv hv, Moebius.onPlane_inv (mul_mem_upper hl.1 hw'u)] at h3
      refine ⟨l, hl, ?_⟩
      rw [h2, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hl.1, (norm_perp hab hw'u).2 (by rw [← hμ, hμw]; exact hw)]
    · exact absurd hh (hnoN g g3 h)
  -- isolation
  have hiso : ∀ {N N' : Seg} {a b a' b' : ℝ}, Perp L N a b → InjOn Q (geod a b) → Disjoint (Q '' geod a b) (Q '' geod a' b') → (∀ e ∈ ({a, b, a', b'} : Set ℝ), ∃ K : Set ℂ, e ∈ limitSet Q K ∧ ∀ w ∈ upper, 0 < infDist (Q w) K) →
      ∀ v ∈ upper, ‖v‖ = markRadius L a → ∀ᶠ u in 𝓝 v, u ∈ upper → (Q ∘ μ.onPlane) u ∈ Q '' geod a b ∪ Q '' geod a' b' → ‖u‖ = markRadius L a := by
    intro N _ a b a' b' hab hia hda hea v hv hvn
    have h1 := (norm_perp hab hv).1 hvn
    have h2 := eventually_perp hQ.holo hd hia hda h1 fun e he => by
      obtain ⟨K, k1, k2⟩ := hea e he; exact ⟨K, k1, k2 _ h1.1⟩
    have h3 := (hμd v hv).1.continuousAt.eventually h2
    filter_upwards [h3] with u hu huu hAB
    exact (norm_perp hab huu).2 (hu (hμu u huu) hAB)
  refine ⟨fun v hv => (hcomp v hv).differentiableAt.differentiableWithinAt, fun v hv => ?_, markRadius_pos hp.mem, markRadius_pos hp'.mem, hdis, fun v hv e => ⟨_, (norm_perp hp hv).1 e, rfl⟩, fun v hv e => ⟨_, (norm_perp hp' hv).1 e, rfl⟩,
    hland hM hLM hno hp, hland hM' hLM' hno' hp', ?_, hiso (N' := M') hp hi hdis hends, ?_⟩
  · rw [(hcomp v hv).deriv]; exact mul_ne_zero (hd _ (hμu v hv)) (hμd v hv).2
  · obtain ⟨f, f1, ⟨v, hv, hfv⟩, f3, f4⟩ := hstab
    obtain ⟨h, hh⟩ := hk f f1 L hL L hL L.a (Moebius.left_mem L) f3 (by rw [f4]; exact Moebius.left_mem L)
    obtain ⟨l, hl, hl'⟩ := dil_of_fix f1 h hh
    have hl1 : l ≠ 1 := by
      rintro rfl
      have h1 := hl' (μ.inv.onPlane v) (Moebius.onPlane_im hv)
      rw [← hμ, toMark_right hv, ofReal_one, one_mul, toMark_right hv] at h1
      exact hfv h1
    rcases lt_or_gt_of_ne hl1 with h1 | h1
    · exact ⟨l⁻¹, (one_lt_inv₀ hl.1).2 h1, hl.inv⟩
    · exact ⟨l, h1, hl⟩
  · intro v hv hvn
    have h1 := hiso (N' := M) hp' hi' hdis.symm (fun e he => hends e (by simp only [mem_insert_iff, mem_singleton_iff] at he ⊢; tauto)) v hv hvn
    filter_upwards [h1] with u hu huu hAB
    exact hu huu (by rw [union_comm]; exact hAB)

end

end MLC.Waves
