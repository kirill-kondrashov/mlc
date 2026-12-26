import Mlc.Research.SeparatedCycle
import Mlc.Research.ParabolicNear

/-!
# A ray of the period of the cycle lands at a separated parabolic cycle

Let `f_{c₀}`, `c₀ ∈ M`, have a cycle of the exact period `n ≥ 2` with the multiplier `1`, and let pairs of rational rays that fall on repelling cycles separate
its points. **Then a ray fixed by `n` doublings lands at the cycle** (`CycleClasses.exists_ray_lands`).

Proof. The pull-back of a characteristic pair (`exists_return`) gives two arcs `(x, y)`, `(x', y')` that `2^n` maps onto `(a, b) ⊇ (x, y')`, with the fixed
angles `θ`, `θ'`. Suppose that neither ray lands at the cycle. Then they land at repelling points, also for `c` near `c₀`. There is such a `c ∈ M` where all
fixed points of `f_c^n` are repelling (`exists_all_repelling`), and two of them are near `ζ`. The rays at both are in the two arcs, and none is `θ` or `θ'`.
This is impossible (`false_of_two_orbits`): for a set `O` of rays at one point let `u` be the largest one in `(x, y)`; then `u > θ`, and the image of `u` is in
`(x', y')`. If `u < u'` for the other point, the image of `u'` is larger than the image of `u`, but it is between `u` and this image, as the rays do not cross.

By hand: the landing theorem at a parabolic point is due to Douady; this proof is for this case only and was not taken from a source. No improvement on the
literature.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c c₀ ζ p p' : ℂ} {N n : ℕ} {a b x y x' y' θ θ' : ℝ} {v w w' : ℂ} {m m' : ℤ}

/-- **The sides of a repelling pair are stable** in the parameter and in the point. -/
theorem RepPair.side_eventually (hc : c₀ ∈ MandelbrotSet) (P : RegPt c₀ ζ) (R : RepPair c₀ a b v) (h : PtSide (psiU c₀) a b v p) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, p), q.1 ∈ MandelbrotSet → ∃ v', Lands q.1 a v' ∧ Lands q.1 b v' ∧ PtSide (psiU q.1) a b v' q.2 := by
  obtain ⟨φ, s, hs, h1, h2, hJ⟩ := h
  obtain ⟨k, l, m₁, m₂, hl, hm₁, hm₂, hr⟩ := R.rep
  have hd : deriv ((fc c₀)^[k]) v ≠ 0 := fun h => by
    obtain ⟨i, -, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c₀ _ _).1 h
    exact R.iterate_ne_zero hc P i h0
  obtain ⟨δ, hδ, H⟩ := side_stable hc hl hm₁ hm₂ (R.left.iterate hc k) (R.right.iterate hc k) hr R.left R.right hd hs hJ
  filter_upwards [ball_mem_nhds (c₀, p) hδ] with q hq hqM
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hq
  obtain ⟨-, E1, E2, u, -, -, h3, h4, h5, h6, -, -, h9⟩ := H q.1 hq.1
  have hexp : Real.exp (green_function q.1 0) = 1 := exp_green_zero_of_mem hqM
  have hJ' : JoinedOff (contGraph E1 E2 u) q.2 (extRay (psiU q.1) φ s) := h9 _ hq.2
  rw [contGraph_eq_rayGraph hqM h5 h6] at hJ'
  refine ⟨u, h3.congr' ?_, h4.congr' ?_, φ, s, hs, h1, h2, hJ'⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs using h5 s (by rw [hexp]; exact hs)
  · filter_upwards [self_mem_nhdsWithin] with s hs using h6 s (by rw [hexp]; exact hs)

/-- A ray at a point of the side `(a, b)` has its angle in `(a, b)`. -/
lemma mem_of_ptSide (hc : c ∈ MandelbrotSet) (hab : a < b) (hba : b < a + 1) (ha : Lands c a v) (hb : Lands c b v) (h : PtSide (psiU c) a b v p) {s : ℝ}
    (hs : Lands c s p) : ∃ k : ℤ, a < s + k ∧ s + k < b := by
  obtain ⟨k, k1, k2⟩ : ∃ k : ℤ, a < s + k ∧ s + k ≤ a + 1 := by
    refine ⟨⌊a - s⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (a - s), Int.floor_le (a - s)]
  have hne : p ≠ v := fun e => h.not_mem (e ▸ Or.inl rfl)
  have hk := hs.add_int k
  refine ⟨k, k1, not_le.1 fun h1 => ?_⟩
  rcases h1.eq_or_lt with h1 | h1
  · exact hne (tendsto_nhds_unique hk (h1 ▸ hb))
  rcases k2.eq_or_lt with k2 | k2
  · exact hne (tendsto_nhds_unique hk (k2 ▸ ha.add_one))
  exact not_side_opposite hc hab hba ha hb h ((isInvBottcher_psiU hc).ptSide_of_landing (by linarith) (tendsto_extRay_of_dynRay hb) h1 k2
    (tendsto_extRay_of_dynRay hk) hne)

/-- The angles of a return: `2^n` maps the arcs `(x, y)` and `(x', y')` onto `(a, b)`, with the fixed angles `θ`, `θ'`. -/
structure ArcMap (n : ℕ) (a b x y x' y' θ θ' : ℝ) (m m' : ℤ) : Prop where
  pos : 1 ≤ n
  len : b < a + 1
  h₁ : a ≤ x
  h₂ : y < x'
  h₃ : y' ≤ b
  ex : (2 : ℝ) ^ n * x = a + m
  ey : (2 : ℝ) ^ n * y = b + m
  ex' : (2 : ℝ) ^ n * x' = a + m'
  ey' : (2 : ℝ) ^ n * y' = b + m'
  per : (2 : ℝ) ^ n * θ = θ + m
  per' : (2 : ℝ) ^ n * θ' = θ' + m'

/-- A finite set of angles in the arcs that is kept by `n` doublings and does not contain the fixed angles. -/
structure ArcOrb (n : ℕ) (x y x' y' θ θ' : ℝ) (O : Set ℝ) : Prop where
  fin : O.Finite
  ne : O.Nonempty
  mem : ∀ s ∈ O, (x < s ∧ s < y) ∨ (x' < s ∧ s < y')
  map : ∀ s ∈ O, ∃ s' ∈ O, ∃ l : ℤ, (2 : ℝ) ^ n * s = s' + l
  ne_left : θ ∉ O
  ne_right : θ' ∉ O

namespace ArcMap

variable (A : ArcMap n a b x y x' y' θ θ' m m') {O O' : Set ℝ}
include A

lemma one_lt : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by have := A.pos; omega)

lemma bounds (B : ArcOrb n x y x' y' θ θ' O) {s : ℝ} (hs : s ∈ O) : a < s ∧ s < b := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := A.h₁
  have h4 := A.h₂
  have h3 := A.h₃
  rcases B.mem s hs with h | h
  · constructor
    · linarith [h.1]
    · by_contra hb
      have : (2 : ℝ) ^ n * x' < 2 ^ n * y' := by
        nlinarith [A.ex', A.ey', A.ex, A.ey, mul_lt_mul_of_pos_left (h.1.trans h.2) h2]
      nlinarith [lt_of_mul_lt_mul_left this h2.le]
  · constructor
    · have : (2 : ℝ) ^ n * x < 2 ^ n * y := by
        nlinarith [A.ex', A.ey', A.ex, A.ey, mul_lt_mul_of_pos_left (h.1.trans h.2) h2]
      nlinarith [lt_of_mul_lt_mul_left this h2.le]
    · linarith [h.2]

/-- The image in the first arc. -/
lemma image_left (B : ArcOrb n x y x' y' θ θ' O) {s : ℝ} (hs : s ∈ O) (h : s < y) : θ + 2 ^ n * (s - θ) ∈ O := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hx : x < s := by
    rcases B.mem s hs with h1 | h1
    · exact h1.1
    · linarith [A.h₂, h1.1]
  obtain ⟨s', hs', l, hl⟩ := B.map s hs
  obtain ⟨h3, h4⟩ := A.bounds B hs'
  have h5 := mul_lt_mul_of_pos_left hx h2
  have h6 := mul_lt_mul_of_pos_left h h2
  have hlen := A.len
  have e : l = m := by
    have e1 : (l : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith [A.ey]
    have e2 : ((m - 1 : ℤ) : ℝ) < (l : ℝ) := by push_cast; linarith [A.ex]
    have e1 := Int.cast_lt.1 e1
    have e2 := Int.cast_lt.1 e2
    omega
  have : θ + 2 ^ n * (s - θ) = s' := by rw [e] at hl; linear_combination hl - A.per
  rwa [this]

/-- The image in the second arc. -/
lemma image_right (B : ArcOrb n x y x' y' θ θ' O) {s : ℝ} (hs : s ∈ O) (h : x' < s) : θ' + 2 ^ n * (s - θ') ∈ O := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hx : s < y' := by
    rcases B.mem s hs with h1 | h1
    · linarith [A.h₂, h1.2]
    · exact h1.2
  obtain ⟨s', hs', l, hl⟩ := B.map s hs
  obtain ⟨h3, h4⟩ := A.bounds B hs'
  have h5 := mul_lt_mul_of_pos_left hx h2
  have h6 := mul_lt_mul_of_pos_left h h2
  have hlen := A.len
  have e : l = m' := by
    have e1 : (l : ℝ) < ((m' + 1 : ℤ) : ℝ) := by push_cast; linarith [A.ey']
    have e2 : ((m' - 1 : ℤ) : ℝ) < (l : ℝ) := by push_cast; linarith [A.ex']
    have e1 := Int.cast_lt.1 e1
    have e2 := Int.cast_lt.1 e2
    omega
  have : θ' + 2 ^ n * (s - θ') = s' := by rw [e] at hl; linear_combination hl - A.per'
  rwa [this]

/-- **The largest element of the first arc has its image in the second one.** -/
lemma exists_cross (B : ArcOrb n x y x' y' θ θ' O) : ∃ u ∈ O, u < y ∧ θ < u ∧ x' < θ + 2 ^ n * (u - θ) := by
  have h21 := A.one_lt
  have hd := A.h₂
  obtain ⟨s₀, hs₀, hmin⟩ := B.fin.exists_minimal B.ne
  obtain ⟨s₁, hs₁, hmax⟩ := B.fin.exists_maximal B.ne
  have hmin : ∀ s ∈ O, s₀ ≤ s := fun s hs => (le_total s₀ s).elim id fun h => hmin hs h
  have hmax : ∀ s ∈ O, s ≤ s₁ := fun s hs => (le_total s s₁).elim id fun h => hmax hs h
  have hleft : s₀ < y := by
    rcases B.mem _ hs₀ with h | h
    · exact h.2
    exfalso
    have h1 := hmin _ (A.image_right B hs₀ h.1)
    have h2 := hmax _ (A.image_right B hs₁ (h.1.trans_le (hmax _ hs₀)))
    have h3 : θ' ≤ s₀ := by nlinarith
    have h4 : s₁ ≤ θ' := by nlinarith
    exact B.ne_right (le_antisymm (h3.trans (hmax _ hs₀)) h4 ▸ hs₁)
  have hfin : (O ∩ {s | s < y}).Finite := B.fin.inter_of_left _
  obtain ⟨u, ⟨hu, huy⟩, hu'⟩ := hfin.exists_maximal ⟨s₀, hs₀, hleft⟩
  have hu' : ∀ s ∈ O, s < y → s ≤ u := fun s hs h => (le_total s u).elim id fun h1 => hu' ⟨hs, h⟩ h1
  have huy : u < y := huy
  have h1 := hmin _ (A.image_left B hs₀ hleft)
  have h2 : θ < u := by
    have h3 : θ ≤ s₀ := by nlinarith
    exact lt_of_le_of_ne (h3.trans (hmin _ hu)) fun e => B.ne_left (e ▸ hu)
  have h3 := A.image_left B hu huy
  refine ⟨u, hu, huy, h2, ?_⟩
  rcases B.mem _ h3 with h | h
  · have := hu' _ h3 h.2; nlinarith
  · exact h.1

/-- **Two sets of rays at different points are not both in the arcs.** -/
theorem false_of_two_orbits (hc : c ∈ MandelbrotSet) (B : ArcOrb n x y x' y' θ θ' O) (B' : ArcOrb n x y x' y' θ θ' O') (hne : p ≠ p')
    (hO : ∀ s ∈ O, Lands c s p) (hO' : ∀ s ∈ O', Lands c s p') : False := by
  have key : ∀ {O O' : Set ℝ} {p p' : ℂ} {u u' : ℝ}, ArcOrb n x y x' y' θ θ' O → ArcOrb n x y x' y' θ θ' O' → p ≠ p' → (∀ s ∈ O, Lands c s p) →
      (∀ s ∈ O', Lands c s p') → u ∈ O → u < y → x' < θ + 2 ^ n * (u - θ) → u' ∈ O' → u' < y → u < u' → False := by
    intro O O' p p' u u' B B' hne hO hO' hu huy hcr hu' huy' hlt
    have h1 := A.image_left B hu huy
    have h2 := A.image_left B' hu' huy'
    have hd := A.h₂
    have b0 := A.bounds B hu
    have b1 := A.bounds B h1
    have b2 := A.bounds B' h2
    have hlen := A.len
    obtain ⟨k, k1, k2⟩ := unlinked_of_lands hc hne (hO _ hu) (hO _ h1) (hO' _ hu') (hO' _ h2) (by linarith) hlt (by linarith)
    have e1 : (k : ℝ) < 1 := by linarith
    have e2 : (-1 : ℝ) < k := by linarith
    have e1 : k < 1 := by exact_mod_cast e1
    have e2 : -1 < k := by exact_mod_cast e2
    obtain rfl : k = 0 := by omega
    have : (0 : ℝ) < 2 ^ n := by positivity
    push_cast at k2
    nlinarith
  obtain ⟨u, hu, h1, -, h2⟩ := A.exists_cross B
  obtain ⟨u', hu', h1', -, h2'⟩ := A.exists_cross B'
  rcases lt_trichotomy u u' with h | h | h
  · exact key B B' hne hO hO' hu h1 h2 hu' h1' h
  · exact hne (tendsto_nhds_unique (hO _ hu) (h ▸ hO' _ hu'))
  · exact key B' B hne.symm hO' hO hu' h1' h2' hu h1 h

end ArcMap

/-- The rays at a repelling fixed point of `f_c^n` in the region between two pairs. -/
lemma exists_arcOrb (hc : c ∈ MandelbrotSet) (hxy : x < y) (hyx : y < x') (hxy' : x' < y') (hlen : y' < x + 1) (h₁ : Lands c x w') (h₂ : Lands c y' w')
    (h₃ : Lands c x' w) (h₄ : Lands c (y + 1) w) (s₁ : PtSide (psiU c) x y' w' p) (s₂ : PtSide (psiU c) x' (y + 1) w p) (hp : (fc c)^[n] p = p)
    (hrep : 1 < ‖deriv ((fc c)^[n]) p‖) (hθ : ¬ Lands c θ p) (hθ' : ¬ Lands c θ' p) :
    ∃ O : Set ℝ, ArcOrb n x y x' y' θ θ' O ∧ ∀ s ∈ O, Lands c s p := by
  have harc : ∀ s, Lands c s p → ∃ k : ℤ, (x < s + k ∧ s + k < y) ∨ (x' < s + k ∧ s + k < y') := by
    intro s hs
    obtain ⟨k, k1, k2⟩ := mem_of_ptSide hc (by linarith) hlen h₁ h₂ s₁ hs
    obtain ⟨l, l1, l2⟩ := mem_of_ptSide hc (by linarith) (by linarith) h₃ h₄ s₂ hs
    refine ⟨k, ?_⟩
    have e1 : ((l - k : ℤ) : ℝ) < 2 := by push_cast; linarith
    have e2 : (-1 : ℝ) < (l - k : ℤ) := by push_cast; linarith
    have e1 : l - k < 2 := by exact_mod_cast e1
    have e2 : -1 < l - k := by exact_mod_cast e2
    rcases (by omega : l = k ∨ l = k + 1) with rfl | rfl
    · exact Or.inr ⟨l1, k2⟩
    · push_cast at l2; exact Or.inl ⟨k1, by linarith⟩
  obtain ⟨t, M, hM, ht, hl⟩ := exists_ray_lands_of_repelling hc hp hrep
  have hM1 : (1 : ℝ) < 2 ^ M := one_lt_pow₀ (by norm_num) (by omega)
  have hadd : ∀ {s : ℝ}, (∃ j : ℤ, (2 : ℝ) ^ M * s = s + j) → ∀ k : ℤ, ∃ j : ℤ, (2 : ℝ) ^ M * (s + k) = s + k + j := fun ⟨j, hj⟩ k =>
    ⟨j + (2 ^ M - 1) * k, by push_cast; linear_combination hj⟩
  refine ⟨{s | ((x < s ∧ s < y) ∨ (x' < s ∧ s < y')) ∧ Lands c s p ∧ ∃ j : ℤ, (2 : ℝ) ^ M * s = s + j}, ⟨?_, ?_, fun s hs => hs.1, ?_, fun h => hθ h.2.1,
    fun h => hθ' h.2.1⟩, fun s hs => hs.2.1⟩
  · refine ((Set.finite_Icc ⌊(2 ^ M - 1) * x⌋ ⌈(2 ^ M - 1) * y'⌉).image fun j : ℤ => (j : ℝ) / (2 ^ M - 1)).subset ?_
    rintro s ⟨h, -, j, hj⟩
    have h0 : (0 : ℝ) < 2 ^ M - 1 := by linarith
    have hb : x ≤ s ∧ s ≤ y' := by rcases h with h | h <;> constructor <;> linarith [h.1, h.2]
    have ej : (j : ℝ) = (2 ^ M - 1) * s := by linear_combination -hj
    refine ⟨j, ⟨?_, ?_⟩, by simp only; rw [ej]; field_simp⟩
    · refine Int.floor_le_iff.2 ?_
      rw [ej]; nlinarith [mul_le_mul_of_nonneg_left hb.1 h0.le]
    · refine Int.le_ceil_iff.2 ?_
      rw [ej]; nlinarith [mul_le_mul_of_nonneg_left hb.2 h0.le]
  · obtain ⟨k, hk⟩ := harc t hl
    exact ⟨t + k, hk, hl.add_int k, hadd ht k⟩
  · rintro s ⟨-, h2, j, hj⟩
    have h3 : Lands c (2 ^ n * s) p := by have := h2.iterate hc n; rwa [hp] at this
    obtain ⟨k, hk⟩ := harc _ h3
    refine ⟨2 ^ n * s + k, ⟨hk, h3.add_int k, hadd ⟨2 ^ n * j, by push_cast; linear_combination (2 : ℝ) ^ n * hj⟩ k⟩, -k, by push_cast; ring⟩

/-- The angles of a return. -/
lemma Return.arcMap {d : ℕ} (hd : 1 ≤ d) (T : Return c ζ d a b x y x' y' w w' m m') (hlen : b < a + 1) (L : Limits d x y x' y' θ θ' m m') :
    ArcMap d a b x y x' y' θ θ' m m' := ⟨hd, hlen, T.h₁, T.cut.lt, T.h₄, T.ex, T.ey, T.ex', T.ey', L.per, L.per'⟩

/-- **A ray fixed by `n` doublings lands at the cycle.** -/
theorem CycleClasses.exists_ray_lands (C : CycleClasses c₀ ζ n) (P : ParaPt c₀ ζ n) (hc : c₀ ∈ MandelbrotSet) (hmin : Function.minimalPeriod (fc c₀) ζ = n) :
    ∃ t : ℝ, (∃ l : ℤ, (2 : ℝ) ^ n * t = t + l) ∧ ∃ i, Lands c₀ t ((fc c₀)^[i] ζ) := by
  have hn := P.pos
  obtain ⟨a, b, v, R, hS, O⟩ := C.exists_outer_charPair hc
  obtain ⟨x, y, x', y', w, w', m, m', T⟩ := exists_return C hc R hS O
  obtain ⟨θ, θ', L⟩ := T.exists_limits hn
  by_contra hno
  push Not at hno
  -- a ray fixed by `n` doublings does not land near `ζ`
  have hfar : ∀ {t : ℝ} {l : ℤ}, (2 : ℝ) ^ n * t = t + l → ∃ ε > 0, ∀ᶠ c in 𝓝 c₀, c ∈ MandelbrotSet → ∀ x, Lands c t x → ε ≤ ‖x - ζ‖ := by
    intro t l hl
    obtain ⟨u, hu, hu1, -⟩ := dynRay_lands_periodic hc hn hl
    have hne : ∀ i, (fc c₀)^[i] ζ ≠ u := fun i e => hno t ⟨l, hl⟩ i (e ▸ hu)
    exact eventually_not_lands_near hc hn ⟨l, hl⟩ (fun e => hne 0 e.symm) hu (P.repelling hn hu1 hne)
  obtain ⟨ε₁, hε₁, h₁⟩ := hfar L.per
  obtain ⟨ε₂, hε₂, h₂⟩ := hfar L.per'
  have h₃ := T.outer.side_eventually hc C.reg T.mem
  have hcut := (T.cut.side_or hc (C.reg.reg 0)).resolve_left T.not_cut
  have h₄ := T.cut.opp.side_eventually hc C.reg hcut
  obtain ⟨r₀, R₀, hR₀, r, Tw, hnear⟩ : ∃ _ : ℕ, ∃ R > 0, ∃ r, TwoPts c₀ ζ n R r ∧
      ∀ ε > 0, ∀ᶠ c in 𝓝 c₀, ∀ y, ‖y - ζ‖ < R → (fc c)^[n] y = y → ‖y - ζ‖ < ε := ⟨0, exists_twoPts hn hmin P.mult⟩
  have hall := (((h₁.and h₂).and (hnear _ (lt_min hε₁ hε₂))).and (eventually_of_near hnear h₃)).and
    ((eventually_of_near hnear h₄).and (ball_mem_nhds c₀ Tw.r_pos))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hall
  obtain ⟨c, hcM, hcδ, hrep⟩ := exists_all_repelling hn hmin P.mult hδ
  obtain ⟨⟨⟨⟨g₁, g₂⟩, g₃⟩, g₄⟩, g₅, g₆⟩ := hball (by rwa [dist_eq_norm])
  have hne : c ≠ c₀ := fun e => by
    have := hrep ζ (e ▸ P.fix); rw [e, P.mult, norm_one] at this; exact lt_irrefl _ this
  obtain ⟨p, p', hpp, hiff⟩ := Tw.two c g₆ hne
  have hlt := T.cut.lt
  have hlen : y' < x + 1 := T.outer.len
  have key : ∀ p, ‖p - ζ‖ < R₀ → (fc c)^[n] p = p → ∃ O : Set ℝ, ArcOrb n x y x' y' θ θ' O ∧ ∀ s ∈ O, Lands c s p := by
    intro p hpR hpf
    obtain ⟨u, u1, u2, u3⟩ := g₄ p hpR hpf hcM
    obtain ⟨u', u1', u2', u3'⟩ := g₅ p hpR hpf hcM
    have hlt := g₃ p hpR hpf
    exact exists_arcOrb hcM T.h₂ T.cut.lt T.h₃ hlen u1 u2 u1' u2' u3 u3' hpf (hrep p hpf)
      (fun h => absurd (g₁ hcM p h) (not_le.2 (hlt.trans_le (min_le_left _ _)))) fun h => absurd (g₂ hcM p h) (not_le.2 (hlt.trans_le (min_le_right _ _)))
  obtain ⟨e1, e2⟩ := (hiff p).2 (Or.inl rfl)
  obtain ⟨e1', e2'⟩ := (hiff p').2 (Or.inr rfl)
  obtain ⟨O₁, B, hO⟩ := key p e1 e2
  obtain ⟨O₂, B', hO'⟩ := key p' e1' e2'
  exact (T.arcMap hn R.len L).false_of_two_orbits hcM B B' hpp hO hO'

end

end MLC.Quadratic
