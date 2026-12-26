import Mlc.Research.PrimitivePair
import Mlc.Research.CyclePortrait
import Mlc.Foundations.FDynRayParam

/-!
# Characteristic pairs of angles

Let `c ∈ M`, and let the rays of two rational angles `u ≢ u'` of `f_c` land together at a point whose orbit does not contain `0` and `c`.

* `not_side_double`: if the rays `a < b < a + 1/2` land together, `c` is not on the side `(2a, 2b)` of the image pair: `f` maps the side `(a, b)`,
  which does not contain `0`, onto the side `(2a, 2b)`.
* `side_split`: let three rays `a < t < b` land at one point. A point of `K_c` on the side `(a, b)` is on the side `(a, t)` or `(t, b)`.
* **`exists_charPair`** (characteristic pairs): there is a pair `a < b < a + 1/2` of angles of the two orbits whose rays land together, with `c` on its
  side `(a, b)`, such that no image of `a` and `b` is in `(a, b)` (`OffSector`). It is the shortest pair with `c` on its short side among **all** pairs
  of angles of the two orbits, not only among the images of `(u, u')`: for the rays `k/31` at a fixed point with the rotation number `1/5` and the pair
  `(1/31, 4/31)` the shortest image is not enough, as `2/31` is inside.
* **`sameHalf_of_side`** (one itinerary): for such a pair and `a < φ < b` the angles `2^i a`, `2^i b` are in one of the two halves of the circle cut by
  `φ/2` and `φ/2 + 1/2`, for every `i`.
* **`not_mem_wake_of_parabolic`**: if the parameter rays `a < b` land together at `y`, `OffSector a b` holds and `c ∈ M` is in the wake, then no
  periodic image of `a` or `b` lands for `f_c` at a point with the multiplier `1`.

By hand: classical (Thurston's minors, Milnor's characteristic arcs). No improvement on the literature.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-! ## The sides -/

lemma critical_value_mem_K (hc : c ∈ MandelbrotSet) : c ∈ K c := by
  have : fc c 0 ∈ K c := fc_mem_K_iff.2 (zero_mem_K hc)
  rwa [fc_zero_eq] at this

/-- **The critical value is not on the image of a short side.** -/
theorem not_side_double (hc : c ∈ MandelbrotSet) {a b : ℝ} {u : ℂ} (hab : a < b) (hba : b < a + 1 / 2) (ha : Lands c a u) (hb : Lands c b u) :
    ¬ PtSide (psiU c) (2 * a) (2 * b) (fc c u) c := by
  intro h
  have hψ := isInvBottcher_psiU hc
  have h1 : c ∈ fc c '' {p | PtSide (psiU c) a b u p} := by
    rw [image_fc_ptSide hψ hc hab hba (tendsto_extRay_of_dynRay ha) (tendsto_extRay_of_dynRay hb)]; exact h
  obtain ⟨x, hx, hxc⟩ := h1
  have h0 : x = 0 := by
    rw [fc_eq] at hxc
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hxc)
  subst h0
  exact PtSide.not_neg_of_lt hψ hc hba (tendsto_extRay_of_dynRay ha) (tendsto_extRay_of_dynRay hb) hx (by rw [neg_zero]; exact hx)

/-- Transfer to a larger sector, with possibly equal ends. -/
theorem PtSide.mono_of_le (hc : c ∈ MandelbrotSet) {a b a' b' : ℝ} {w w' p : ℂ} (haa : a' ≤ a) (hab : a < b) (hbb : b ≤ b') (hba' : b' < a' + 1)
    (ha : Lands c a w) (hb : Lands c b w) (ha' : Lands c a' w') (hb' : Lands c b' w') (hp : PtSide (psiU c) a b w p) :
    PtSide (psiU c) a' b' w' p := by
  have hψ := isInvBottcher_psiU hc
  rcases haa.eq_or_lt with rfl | haa
  · obtain rfl := tendsto_nhds_unique ha ha'
    rcases hbb.eq_or_lt with rfl | hbb
    · exact hp
    · exact hp.mono_left hψ hc hab hbb hba' (tendsto_extRay_of_dynRay ha) (tendsto_extRay_of_dynRay hb) (tendsto_extRay_of_dynRay hb')
  rcases hbb.eq_or_lt with rfl | hbb
  · obtain rfl := tendsto_nhds_unique hb hb'
    obtain ⟨φ, s, hs, h1, h2, q, hq0, hq1, hq⟩ := hp
    have e : extRay (psiU c) a' = extRay (psiU c) (a' + 1) := by
      funext s
      have := extRay_add_int (psiU c) a' 1 s
      push_cast at this
      exact this.symm
    have hq' := hψ.path_not_mem_opposite hc hab (by linarith) (tendsto_extRay_of_dynRay ha) (tendsto_extRay_of_dynRay hb) (b₁ := a') (b₂ := a')
      e e ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (tendsto_extRay_of_dynRay ha') hs ⟨h1, h2⟩ q hq1 hq
    refine ⟨φ, s, hs, by linarith, h2, q, hq0, hq1, fun t ht => ?_⟩
    rcases ht with e | ⟨r, hr, e | e⟩
    · exact hq t (Or.inl e)
    · exact hq' t (Or.inr ⟨r, hr, Or.inl e⟩)
    · exact hq t (Or.inr ⟨r, hr, Or.inr e⟩)
  · exact hp.mono hψ hc haa hbb hba' (tendsto_extRay_of_dynRay ha) (tendsto_extRay_of_dynRay hb) (tendsto_extRay_of_dynRay hb')

/-- Every point of the exterior is on a ray. -/
lemma exists_extRay_eq {ψ : ℂ → ℂ} {u : ℂ} (hu : 1 < ‖u‖) : ∃ φ s : ℝ, 0 < s ∧ ψ u = extRay ψ φ s := by
  refine ⟨Complex.arg u / (2 * π), Real.log ‖u‖, Real.log_pos hu, ?_⟩
  unfold extRay
  congr 1
  have h2 : (((2 * π * (Complex.arg u / (2 * π)) : ℝ)) : ℂ) = (Complex.arg u : ℂ) := by push_cast; field_simp
  rw [h2, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith : 0 < ‖u‖), mul_comm]
  exact (Complex.norm_mul_exp_arg_mul_I u).symm

/-- **Three rays at one point.** -/
theorem side_split (hc : c ∈ MandelbrotSet) {a t b : ℝ} {w p : ℂ} (hat : a < t) (htb : t < b) (hba : b < a + 1) (ha : Lands c a w)
    (ht : Lands c t w) (hb : Lands c b w) (hpK : p ∈ K c) (hp : PtSide (psiU c) a b w p) : PtSide (psiU c) a t w p ∨ PtSide (psiU c) t b w p := by
  have hψ := isInvBottcher_psiU hc
  have hpw : p ≠ w := fun e => PtSide.not_mem hp (Or.inl e)
  set Γ : Set ℂ := rayGraph (psiU c) a t w ∪ rayGraph (psiU c) t b w with hΓ
  have hcl : IsClosed Γ := (hψ.toExt.isClosed_rayGraph (tendsto_extRay_of_dynRay ha) (tendsto_extRay_of_dynRay ht)).union
    (hψ.toExt.isClosed_rayGraph (tendsto_extRay_of_dynRay ht) (tendsto_extRay_of_dynRay hb))
  have hΓK : Γ ∩ K c ⊆ {w} := by
    rintro y ⟨hy | hy, hyK⟩
    · exact rayGraph_inter_K hc hy hyK
    · exact rayGraph_inter_K hc hy hyK
  obtain ⟨y, hyK, q, hq0, hq1, hq⟩ := exists_joinedOff_not_mem hcl (filled_julia_set_compact c) hΓK (x := p) fun h => hpw (hΓK ⟨h, hpK⟩)
  obtain ⟨u, hu, rfl⟩ := hψ.surj y hyK
  obtain ⟨φ₀, s, hs, hφ₀⟩ : ∃ φ₀ s : ℝ, 0 < s ∧ psiU c u = extRay (psiU c) φ₀ s := exists_extRay_eq hu
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, a < φ₀ + m ∧ φ₀ + m ≤ a + 1 := by
    refine ⟨⌊a - φ₀⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (a - φ₀), Int.floor_le (a - φ₀)]
  rw [hφ₀, ← extRay_add_int (psiU c) φ₀ m s] at hq1
  set φ := φ₀ + m with hφ
  have hoff := hq 1
  rw [hq1] at hoff
  have h1 : φ ≠ t := fun e => hoff (Or.inl (Or.inr ⟨s, hs, Or.inr (by rw [e])⟩))
  have h2 : φ ≠ b := fun e => hoff (Or.inr (Or.inr ⟨s, hs, Or.inr (by rw [e])⟩))
  have h3 : φ ≠ a + 1 := fun e => hoff (Or.inl (Or.inr ⟨s, hs, Or.inl (by rw [e, extRay_add_one])⟩))
  rcases lt_or_gt_of_ne h1 with h | h
  · exact Or.inl ⟨φ, s, hs, hm1, h, q, hq0, hq1, fun x hx => hq x (Or.inl hx)⟩
  rcases lt_or_gt_of_ne h2 with h' | h'
  · exact Or.inr ⟨φ, s, hs, h, h', q, hq0, hq1, fun x hx => hq x (Or.inr hx)⟩
  exfalso
  refine not_side_opposite hc (hat.trans htb) hba ha hb hp ⟨φ, s, hs, h', lt_of_le_of_ne hm2 h3, q, hq0, hq1, fun x hx => ?_⟩
  rcases hx with e | ⟨r, hr, e | e⟩
  · exact hq x (Or.inl (Or.inl e))
  · exact hq x (Or.inr (Or.inr ⟨r, hr, Or.inr e⟩))
  · rw [extRay_add_one] at e
    exact hq x (Or.inl (Or.inr ⟨r, hr, Or.inl e⟩))

/-! ## One itinerary -/

/-- The angles `x`, `y` are in one open half of the circle cut by `φ/2` and `φ/2 + 1/2` (`κ = 0` or `κ = 1/2`). -/
def SameHalf (φ x y : ℝ) : Prop :=
  ∃ (k l : ℤ) (κ : ℝ), (κ = 0 ∨ κ = 1 / 2) ∧ (φ / 2 < x + k - κ ∧ x + k - κ < φ / 2 + 1 / 2) ∧ φ / 2 < y + l - κ ∧ y + l - κ < φ / 2 + 1 / 2

lemma Lands.add_int {a : ℝ} {w : ℂ} (h : Lands c a w) (k : ℤ) : Lands c (a + k) w := tendsto_dynRay_add_int k rfl h

lemma landing_eq_zero_of_half (hc : c ∈ MandelbrotSet) {x : ℝ} {v : ℂ} (h : Lands c x v) (h' : Lands c (x + 1 / 2) v) : v = 0 :=
  self_eq_neg.1 (tendsto_nhds_unique h' (h.add_half hc))

/-- Two rays at one point, in different halves. -/
lemma false_of_halves (hc : c ∈ MandelbrotSet) {a b φ x y : ℝ} {w v : ℂ} (ha : Lands c a w) (hb : Lands c b w)
    (hs : PtSide (psiU c) a b w c) (h1 : a < φ) (h2 : φ < b) (hx : Lands c x v) (hy : Lands c y v) (hv : v ≠ 0)
    (hox : ∀ l : ℤ, ¬ (a < 2 * x + l ∧ 2 * x + l < b)) (hoy : ∀ l : ℤ, ¬ (a < 2 * y + l ∧ 2 * y + l < b))
    (hx1 : φ / 2 < x) (hx2 : x < φ / 2 + 1 / 2) (hy1 : φ / 2 + 1 / 2 < y) (hy2 : y < φ / 2 + 1) : False := by
  have ox := hox (-1)
  have ox0 := hox 0
  have oy := hoy (-1)
  have oy2 := hoy (-2)
  push_cast at ox ox0 oy oy2
  rcases lt_trichotomy (y - x) (1 / 2) with h | h | h
  · have e1 : 2 * x ≤ a + 1 := by by_contra h3; exact ox ⟨by linarith, by linarith⟩
    have e2 : b + 1 ≤ 2 * y := by by_contra h3; exact oy ⟨by linarith, by linarith⟩
    refine not_side_double hc (by linarith) (by linarith) hx hy ?_
    have hs1 := hs.add_int 1
    push_cast at hs1
    exact hs1.mono_of_le hc e1 (by linarith) e2 (by linarith) ha.add_one hb.add_one (tendsto_dynRay_double hc hx) (tendsto_dynRay_double hc hy)
  · exact hv (landing_eq_zero_of_half hc hx (by rwa [show x + 1 / 2 = y by linarith]))
  · have e1 : 2 * (y - 1) ≤ a := by by_contra h3; exact oy2 ⟨by linarith, by linarith⟩
    have e2 : b ≤ 2 * x := by by_contra h3; exact ox0 ⟨by linarith, by linarith⟩
    have hy' : Lands c (y - 1) v := by simpa [sub_eq_add_neg] using hy.add_int (-1)
    refine not_side_double hc (by linarith) (by linarith) hy' hx ?_
    exact hs.mono_of_le hc e1 (by linarith) e2 (by linarith) ha hb (tendsto_dynRay_double hc hy') (tendsto_dynRay_double hc hx)

/-- **One itinerary.** Let `c` be on the side `(a, b)` of a landing pair, and let no image of `a`, `b` be in `(a, b)`. Then for `a < φ < b` the angles
`2^i a`, `2^i b` are in one half of the circle cut by `φ/2`, `φ/2 + 1/2`. -/
theorem sameHalf_of_side (hc : c ∈ MandelbrotSet) {a b : ℝ} {w : ℂ} (ha : Lands c a w) (hb : Lands c b w)
    (hs : PtSide (psiU c) a b w c) (O : OffSector a b) (hw : ∀ i, (fc c)^[i] w ≠ 0) {φ : ℝ} (h1 : a < φ) (h2 : φ < b) (i : ℕ) :
    SameHalf φ (2 ^ i * a) (2 ^ i * b) := by
  have norm : ∀ x : ℝ, (∀ l : ℤ, ¬ (a < 2 * x + l ∧ 2 * x + l < b)) → ∃ (k : ℤ) (κ : ℝ), (κ = 0 ∨ κ = 1 / 2) ∧
      φ / 2 < x + k - κ ∧ x + k - κ < φ / 2 + 1 / 2 := by
    intro x hx
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, φ / 2 < x + k ∧ x + k ≤ φ / 2 + 1 := by
      refine ⟨⌊φ / 2 - x⌋ + 1, ?_, ?_⟩ <;> push_cast <;> linarith [Int.lt_floor_add_one (φ / 2 - x), Int.floor_le (φ / 2 - x)]
    have n1 : x + k ≠ φ / 2 + 1 := fun e => hx (2 * k - 2) (by push_cast; constructor <;> linarith)
    have n2 : x + k ≠ φ / 2 + 1 / 2 := fun e => hx (2 * k - 1) (by push_cast; constructor <;> linarith)
    rcases lt_or_gt_of_ne n2 with h | h
    · exact ⟨k, 0, Or.inl rfl, by linarith, by linarith⟩
    · exact ⟨k, 1 / 2, Or.inr rfl, by linarith, by linarith [lt_of_le_of_ne hk2 n1]⟩
  have o1 : ∀ l : ℤ, ¬ (a < 2 * (2 ^ i * a) + l ∧ 2 * (2 ^ i * a) + l < b) := fun l => by
    have := (O (i + 1) l).1
    rwa [pow_succ', mul_assoc] at this
  have o2 : ∀ l : ℤ, ¬ (a < 2 * (2 ^ i * b) + l ∧ 2 * (2 ^ i * b) + l < b) := fun l => by
    have := (O (i + 1) l).2
    rwa [pow_succ', mul_assoc] at this
  obtain ⟨k, κ, hκ, k1, k2⟩ := norm _ o1
  obtain ⟨l, κ', hκ', l1, l2⟩ := norm _ o2
  have la := (ha.iterate hc i).add_int k
  have lb := (hb.iterate hc i).add_int l
  have shift : ∀ {x : ℝ} (k : ℤ), (∀ l : ℤ, ¬ (a < 2 * x + l ∧ 2 * x + l < b)) → ∀ l : ℤ, ¬ (a < 2 * (x + k) + l ∧ 2 * (x + k) + l < b) :=
    fun {x} k h l => by
      have := h (2 * k + l)
      push_cast at this
      rwa [show 2 * (x + k) + (l : ℝ) = 2 * x + (2 * k + l) by ring]
  by_cases e : κ = κ'
  · subst e
    exact ⟨k, l, κ, hκ, ⟨k1, k2⟩, l1, l2⟩
  exfalso
  rcases hκ with rfl | rfl <;> rcases hκ' with rfl | rfl
  · exact e rfl
  · exact false_of_halves hc ha hb hs h1 h2 la lb (hw i) (shift k o1) (shift l o2) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact false_of_halves hc ha hb hs h1 h2 lb la (hw i) (shift l o2) (shift k o1) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact e rfl

/-! ## The shortest pair -/

/-- `x` is, modulo `1`, an image of `u` or `u'` under doubling. -/
def InOrb (u u' x : ℝ) : Prop := ∃ (i : ℕ) (l : ℤ), x = 2 ^ i * u + l ∨ x = 2 ^ i * u' + l

lemma InOrb.add_int {u u' x : ℝ} (h : InOrb u u' x) (k : ℤ) : InOrb u u' (x + k) := by
  obtain ⟨i, l, h | h⟩ := h
  · exact ⟨i, l + k, Or.inl (by rw [h]; push_cast; ring)⟩
  · exact ⟨i, l + k, Or.inr (by rw [h]; push_cast; ring)⟩

lemma InOrb.double {u u' x : ℝ} (h : InOrb u u' x) : InOrb u u' (2 * x) := by
  obtain ⟨i, l, h | h⟩ := h
  · exact ⟨i + 1, 2 * l, Or.inl (by rw [h]; push_cast; ring)⟩
  · exact ⟨i + 1, 2 * l, Or.inr (by rw [h]; push_cast; ring)⟩

/-- The images of a preperiodic angle are finitely many modulo `1`. -/
lemma finite_fract_orbit {u : ℝ} {k p : ℕ} (hp : 1 ≤ p) {m : ℤ} (hm : (2 : ℝ) ^ p * (2 ^ k * u) = 2 ^ k * u + m) :
    {x : ℝ | ∃ i : ℕ, x = Int.fract (2 ^ i * u)}.Finite := by
  have key : ∀ i : ℕ, ∃ j < k + p, Int.fract (2 ^ i * u) = Int.fract (2 ^ j * u) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rcases lt_or_ge i (k + p) with h | h
      · exact ⟨i, h, rfl⟩
      · obtain ⟨j, hj, e⟩ := ih (i - p) (by omega)
        refine ⟨j, hj, e ▸ ?_⟩
        obtain ⟨t, rfl⟩ : ∃ t, i = t + k + p := ⟨i - k - p, by omega⟩
        rw [show t + k + p - p = t + k by omega]
        have : (2 : ℝ) ^ (t + k + p) * u = 2 ^ (t + k) * u + ((2 ^ t * m : ℤ) : ℝ) := by
          push_cast
          linear_combination (2 : ℝ) ^ t * hm
        rw [this, Int.fract_add_intCast]
  refine ((Finset.range (k + p)).finite_toSet.image fun j => Int.fract (2 ^ j * u)).subset ?_
  rintro x ⟨i, rfl⟩
  obtain ⟨j, hj, e⟩ := key i
  exact ⟨j, by simpa using hj, e.symm⟩

/-- The rays `x < y < x + 1/2` of the two orbits land together at a point of the orbit of `w`. -/
structure ShortPair (c : ℂ) (u u' : ℝ) (w : ℂ) (x y : ℝ) (v : ℂ) : Prop where
  lt : x < y
  len : y < x + 1 / 2
  orb₁ : InOrb u u' x
  orb₂ : InOrb u u' y
  land₁ : Lands c x v
  land₂ : Lands c y v
  mem : ∃ i, v = (fc c)^[i] w

/-- The length of a short pair with `c` on its short side. -/
def CritLen (c : ℂ) (u u' : ℝ) (w : ℂ) (d : ℝ) : Prop := ∃ x y v, ShortPair c u u' w x y v ∧ PtSide (psiU c) x y v c ∧ d = y - x

variable {u u' : ℝ} {w : ℂ}

lemma ShortPair.critLen_mem {x y : ℝ} {v : ℂ} (S : ShortPair c u u' w x y v) (hs : PtSide (psiU c) x y v c) : CritLen c u u' w (y - x) :=
  ⟨x, y, v, S, hs, rfl⟩

/-- **The image of a short pair.** Its length doubles, or its short side contains `c`. -/
lemma ShortPair.step (hc : c ∈ MandelbrotSet) (h0 : ∀ i, (fc c)^[i] w ≠ 0) (h1 : ∀ i, (fc c)^[i] w ≠ c) {x y : ℝ} {v : ℂ}
    (S : ShortPair c u u' w x y v) :
    ShortPair c u u' w (2 * x) (2 * y) (fc c v) ∨
      (ShortPair c u u' w (2 * y) (2 * x + 1) (fc c v) ∧ CritLen c u u' w (2 * x + 1 - 2 * y)) := by
  obtain ⟨i, hi⟩ := S.mem
  have hv0 : v ≠ 0 := hi ▸ h0 i
  have hm : ∃ i, fc c v = (fc c)^[i] w := ⟨i + 1, by rw [Function.iterate_succ_apply', ← hi]⟩
  have hvc : fc c v ≠ c := by obtain ⟨j, hj⟩ := hm; exact hj ▸ h1 j
  have l1 : Lands c (2 * x) (fc c v) := tendsto_dynRay_double hc S.land₁
  have l2 : Lands c (2 * y) (fc c v) := tendsto_dynRay_double hc S.land₂
  have hlt := S.lt
  have hlen := S.len
  rcases lt_trichotomy (y - x) (1 / 4) with h | h | h
  · exact Or.inl ⟨by linarith, by linarith, S.orb₁.double, S.orb₂.double, l1, l2, hm⟩
  · exfalso
    have h2 := landing_eq_zero_of_half hc l1 (by rwa [show 2 * x + 1 / 2 = 2 * y by linarith])
    obtain ⟨j, hj⟩ := hm
    exact h0 j (hj ▸ h2)
  · refine Or.inr ?_
    have S' : ShortPair c u u' w (2 * y) (2 * x + 1) (fc c v) :=
      ⟨by linarith, by linarith, S.orb₂.double, by simpa using S.orb₁.double.add_int 1, l2, l1.add_one, hm⟩
    refine ⟨S', S'.critLen_mem ?_⟩
    have hoff : c ∉ rayGraph (psiU c) (2 * x) (2 * y) (fc c v) := fun h => hvc (rayGraph_inter_K hc h (critical_value_mem_K hc)).symm
    exact (side_or_opposite hc (by linarith) (by linarith) l1 l2 hoff).resolve_left (not_side_double hc hlt (by linarith) S.land₁ S.land₂)

/-- **Characteristic pairs.** Let the rays of the preperiodic angles `u`, `u'` with different values modulo `1` land together at `w`, and let the orbit of
`w` not contain `0` and `c`. Then there is a pair of angles of the two orbits that lands together, has `c` on its short side, and whose sector contains no
image of its ends. It is the shortest pair with `c` on its short side. -/
theorem exists_charPair_min (hc : c ∈ MandelbrotSet) {k p : ℕ} (hp : 1 ≤ p) {m m' : ℤ} (hm : (2 : ℝ) ^ p * (2 ^ k * u) = 2 ^ k * u + m)
    (hm' : (2 : ℝ) ^ p * (2 ^ k * u') = 2 ^ k * u' + m') (hne : ∀ l : ℤ, u' ≠ u + l) (hu : Lands c u w) (hu' : Lands c u' w)
    (h0 : ∀ i, (fc c)^[i] w ≠ 0) (h1 : ∀ i, (fc c)^[i] w ≠ c) :
    ∃ a b v, ShortPair c u u' w a b v ∧ PtSide (psiU c) a b v c ∧ OffSector a b ∧ ∀ e, CritLen c u u' w e → b - a ≤ e := by
  -- finitely many lengths
  have hfin : {d | CritLen c u u' w d}.Finite := by
    have hF := (finite_fract_orbit hp hm).union (finite_fract_orbit hp hm')
    have horb : ∀ x, InOrb u u' x → Int.fract x ∈ {x : ℝ | ∃ i : ℕ, x = Int.fract (2 ^ i * u)} ∪ {x : ℝ | ∃ i : ℕ, x = Int.fract (2 ^ i * u')} := by
      rintro x ⟨i, l, h | h⟩
      · exact Or.inl ⟨i, by rw [h, Int.fract_add_intCast]⟩
      · exact Or.inr ⟨i, by rw [h, Int.fract_add_intCast]⟩
    refine (hF.image2 (fun x y => Int.fract (y - x)) hF).subset ?_
    rintro d ⟨x, y, v, S, -, rfl⟩
    refine ⟨Int.fract x, horb x S.orb₁, Int.fract y, horb y S.orb₂, ?_⟩
    have e : Int.fract y - Int.fract x = y - x + ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by unfold Int.fract; push_cast; ring
    show Int.fract (Int.fract y - Int.fract x) = y - x
    rw [e, Int.fract_add_intCast, Int.fract_eq_self]
    exact ⟨by linarith [S.lt], by linarith [S.len]⟩
  -- a first short pair
  obtain ⟨x₀, y₀, S₀⟩ : ∃ x y, ShortPair c u u' w x y w := by
    have ou : InOrb u u' u := ⟨0, 0, Or.inl (by simp)⟩
    have ou' : InOrb u u' u' := ⟨0, 0, Or.inr (by simp)⟩
    set l : ℤ := -⌊u' - u⌋ with hl
    have e : u' + l = u + Int.fract (u' - u) := by rw [hl]; unfold Int.fract; push_cast; ring
    have f0 : 0 < Int.fract (u' - u) := lt_of_le_of_ne (Int.fract_nonneg _) fun h => hne ⌊u' - u⌋ (by
      have := Int.fract_add_floor (u' - u); rw [← h] at this; linarith)
    have f1 := Int.fract_lt_one (u' - u)
    rcases lt_trichotomy (Int.fract (u' - u)) (1 / 2) with h | h | h
    · exact ⟨u, u' + l, by linarith, by linarith, ou, ou'.add_int l, hu, hu'.add_int l, 0, rfl⟩
    · exact absurd (landing_eq_zero_of_half hc hu (by rw [← h, ← e]; exact hu'.add_int l)) (h0 0)
    · exact ⟨u' + l, u + 1, by linarith, by linarith, ou'.add_int l, by simpa using ou.add_int 1, hu'.add_int l, hu.add_one, 0, rfl⟩
  -- the length cannot double for ever
  have hnon : {d | CritLen c u u' w d}.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hno : ∀ d, ¬ CritLen c u u' w d := fun d hd => by
      have : d ∈ {d | CritLen c u u' w d} := hd
      rw [hemp] at this; exact this
    have hall : ∀ n : ℕ, ∃ x y v, ShortPair c u u' w x y v ∧ y - x = 2 ^ n * (y₀ - x₀) := by
      intro n
      induction n with
      | zero => exact ⟨x₀, y₀, w, S₀, by ring⟩
      | succ n ih =>
        obtain ⟨x, y, v, S, e⟩ := ih
        rcases S.step hc h0 h1 with S' | ⟨-, h⟩
        · exact ⟨_, _, _, S', by rw [pow_succ]; linear_combination 2 * e⟩
        · exact absurd h (hno _)
    have hd := sub_pos.2 S₀.lt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (y₀ - x₀)) (one_lt_two (α := ℝ))
    obtain ⟨x, y, v, S, e⟩ := hall n
    rw [div_lt_iff₀ hd] at hn
    linarith [S.len]
  obtain ⟨d, ⟨a, b, v, S, hs, rfl⟩, hmin⟩ := hfin.exists_minimal hnon
  have hmin : ∀ e, CritLen c u u' w e → b - a ≤ e := fun e he => by
    rcases le_total (b - a) e with h | h
    · exact h
    · exact hmin he h
  -- the images are not shorter
  have himg : ∀ j : ℕ, ∃ x y, ShortPair c u u' w x y ((fc c)^[j] v) ∧ b - a ≤ y - x ∧
      ((∃ k l : ℤ, x = 2 ^ j * a + k ∧ y = 2 ^ j * b + l) ∨ ∃ k l : ℤ, x = 2 ^ j * b + k ∧ y = 2 ^ j * a + l) := by
    intro j
    induction j with
    | zero => exact ⟨a, b, S, le_rfl, Or.inl ⟨0, 0, by simp, by simp⟩⟩
    | succ j ih =>
      obtain ⟨x, y, S', hd, hxy⟩ := ih
      rw [Function.iterate_succ_apply']
      rcases S'.step hc h0 h1 with h | ⟨h, h2⟩
      · refine ⟨_, _, h, by linarith [S.lt], ?_⟩
        rcases hxy with ⟨k, l, e1, e2⟩ | ⟨k, l, e1, e2⟩
        · exact Or.inl ⟨2 * k, 2 * l, by rw [e1]; push_cast; ring, by rw [e2]; push_cast; ring⟩
        · exact Or.inr ⟨2 * k, 2 * l, by rw [e1]; push_cast; ring, by rw [e2]; push_cast; ring⟩
      · refine ⟨_, _, h, hmin _ h2, ?_⟩
        rcases hxy with ⟨k, l, e1, e2⟩ | ⟨k, l, e1, e2⟩
        · exact Or.inr ⟨2 * l, 2 * k + 1, by rw [e2]; push_cast; ring, by rw [e1]; push_cast; ring⟩
        · exact Or.inl ⟨2 * l, 2 * k + 1, by rw [e2]; push_cast; ring, by rw [e1]; push_cast; ring⟩
  have hab := S.lt
  have hba := S.len
  -- an end of an image inside the sector
  have hin : ∀ {t s : ℝ} {z : ℂ}, InOrb u u' t → Lands c t z → Lands c s z → (∃ n : ℤ, b - a ≤ s - t + n ∧ s - t + n < 1 / 2 ∨
      b - a ≤ t - s + n ∧ t - s + n < 1 / 2) → a < t → t < b → False := by
    intro t s z ot lt ls hts h2 h3
    rcases eq_or_ne z v with rfl | hz
    · rcases side_split hc h2 h3 (by linarith) S.land₁ lt S.land₂ (critical_value_mem_K hc) hs with h | h
      · have := hmin _ (ShortPair.critLen_mem ⟨h2, by linarith, S.orb₁, ot, S.land₁, lt, S.mem⟩ h)
        linarith
      · have := hmin _ (ShortPair.critLen_mem ⟨h3, by linarith, ot, S.orb₂, lt, S.land₂, S.mem⟩ h)
        linarith
    · obtain ⟨k, k1, k2⟩ := unlinked_of_lands hc hz.symm S.land₁ S.land₂ lt ls (by linarith) h2 h3
      obtain ⟨n, ⟨n1, n2⟩ | ⟨n1, n2⟩⟩ := hts
      · have e1 : ((n - k : ℤ) : ℝ) < 1 := by push_cast; linarith
        have e2 : ((0 : ℤ) : ℝ) < (n - k : ℤ) := by push_cast; linarith
        have e1' : n - k < 1 := by exact_mod_cast e1
        have e2' : 0 < n - k := by exact_mod_cast e2
        omega
      · have e1 : ((n + k : ℤ) : ℝ) < 1 := by push_cast; linarith
        have e2 : ((0 : ℤ) : ℝ) < (n + k : ℤ) := by push_cast; linarith
        have e1' : n + k < 1 := by exact_mod_cast e1
        have e2' : 0 < n + k := by exact_mod_cast e2
        omega
  have orb : ∀ {x : ℝ}, InOrb u u' x → ∀ j : ℕ, InOrb u u' (2 ^ j * x) := fun {x} h j => by
    induction j with
    | zero => simpa using h
    | succ j ih => rw [pow_succ', mul_assoc]; exact ih.double
  refine ⟨a, b, v, S, hs, fun j l => ?_, hmin⟩
  obtain ⟨x, y, S', hd, hxy⟩ := himg j
  have la := (S.land₁.iterate hc j).add_int l
  have lb := (S.land₂.iterate hc j).add_int l
  have hlen := S'.len
  constructor
  · rintro ⟨h2, h3⟩
    refine hin ((orb S.orb₁ j).add_int l) la lb ?_ h2 h3
    rcases hxy with ⟨k, k', e1, e2⟩ | ⟨k, k', e1, e2⟩
    · exact ⟨k' - k, Or.inl (by push_cast; constructor <;> linarith)⟩
    · exact ⟨k' - k, Or.inr (by push_cast; constructor <;> linarith)⟩
  · rintro ⟨h2, h3⟩
    refine hin ((orb S.orb₂ j).add_int l) lb la ?_ h2 h3
    rcases hxy with ⟨k, k', e1, e2⟩ | ⟨k, k', e1, e2⟩
    · exact ⟨k' - k, Or.inr (by push_cast; constructor <;> linarith)⟩
    · exact ⟨k' - k, Or.inl (by push_cast; constructor <;> linarith)⟩

/-- **Characteristic pairs.** Let the rays of the preperiodic angles `u`, `u'` with different values modulo `1` land together at `w`, and let the orbit of
`w` not contain `0` and `c`. Then there is a pair of angles of the two orbits that lands together, has `c` on its short side, and whose sector contains no
image of its ends. -/
theorem exists_charPair (hc : c ∈ MandelbrotSet) {k p : ℕ} (hp : 1 ≤ p) {m m' : ℤ} (hm : (2 : ℝ) ^ p * (2 ^ k * u) = 2 ^ k * u + m)
    (hm' : (2 : ℝ) ^ p * (2 ^ k * u') = 2 ^ k * u' + m') (hne : ∀ l : ℤ, u' ≠ u + l) (hu : Lands c u w) (hu' : Lands c u' w)
    (h0 : ∀ i, (fc c)^[i] w ≠ 0) (h1 : ∀ i, (fc c)^[i] w ≠ c) :
    ∃ a b v, ShortPair c u u' w a b v ∧ PtSide (psiU c) a b v c ∧ OffSector a b := by
  obtain ⟨a, b, v, S, hs, O, -⟩ := exists_charPair_min hc hp hm hm' hne hu hu' h0 h1
  exact ⟨a, b, v, S, hs, O⟩

/-! ## No parabolic landing point over the wake -/

/-- **No parabolic landing point over the wake.** Let the parameter rays `a < b` land together at `y`, let no image of `a`, `b` be in `(a, b)`, and let
`c ∈ M` be in the wake. If the ray `φ = 2^k a` or `2^k b` is periodic, `2^d φ ≡ φ`, it does not land for `f_c` at a point with the multiplier `1`. -/
theorem not_mem_wake_of_parabolic (hc : c ∈ MandelbrotSet) {a b : ℝ} {y : ℂ} (hab : a < b) (hba : b < a + 1)
    (h₁ : Tendsto (paraRay a) (𝓝[>] 1) (𝓝 y)) (h₂ : Tendsto (paraRay b) (𝓝[>] 1) (𝓝 y)) (O : OffSector a b) {φ : ℝ} {k : ℕ}
    (hφ : φ = 2 ^ k * a ∨ φ = 2 ^ k * b) {d : ℕ} (hd : 1 ≤ d) {m : ℤ} (hm : (2 : ℝ) ^ d * φ = φ + m) {z : ℂ} (hz : Lands c φ z)
    (hmul : deriv ((fc c)^[d]) z = 1) : c ∉ wake a b y := by
  obtain ⟨j, -, hj⟩ := exists_paraRay_lands_of_parabolic hc hd hm hz hmul
  refine not_mem_wake_of_not_sector h₁ h₂ hab hba (φ := 2 ^ j * φ) (fun l => ?_) hj
  rcases hφ with rfl | rfl
  · have := (O (j + k) l).1
    rwa [pow_add, mul_assoc] at this
  · have := (O (j + k) l).2
    rwa [pow_add, mul_assoc] at this

end

end MLC.Quadratic
