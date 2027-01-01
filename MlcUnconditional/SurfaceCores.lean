import MlcUnconditional.HalfCircles
import MlcUnconditional.WaveStrip

/-!
# The cores of the classes of arcs of a surface

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal. This is in place of the canonical rectangles of Thurston and Kahn (embedded, disjoint for different classes, with almost the full width of the class).

`MarkedCover P 𝓛`: a holomorphic map `P` of the upper half plane whose points with equal images are moved to each other by real Möbius maps (deck transformations) without fixed points that keep the family `𝓛` of intervals (`Keeps`): if a point of one interval is moved into another one, the first interval is moved onto the second. Images that contain infinity are allowed. A class of arcs is a pair of different intervals of `𝓛`, up to these maps.

* `moves_of_meet`: if the regions of two pairs meet after such a map, the map moves one pair onto the other. Some point of the line lies outside the four intervals (`exists_outside`); send it to infinity and use `regions_disjoint`.

* **`MarkedCover.injOn_region`**: `P` is injective on the region of every pair.
* **`MarkedCover.disjoint_image_region`**: the images of the regions of pairs of different classes are disjoint.
* **`MarkedCover.le_width`**: the images of half circles in the region of a pair have width at least `log (m / (64 Λ² g)) / π`, `g` the gap and `m` the shorter length.

A bounded plane domain with at least three holes has such a covering: `exists_markedCover` in `HoleMarks.lean`.
-/

open Set Metric MeasureTheory
open scoped ENNReal Real

namespace MLC.Waves

namespace Moebius

variable {g : Moebius} {L L' : Seg}

/-- A real Möbius map with three fixed points on the line is the identity. -/
lemma eq_id_of_fixed {x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (nx : g.den x ≠ 0) (ny : g.den y ≠ 0) (nz : g.den z ≠ 0) (hx : g.onLine x = x) (hy : g.onLine y = y) (hz : g.onLine z = z) (w : ℂ) (hw : 0 < w.im) : g.onPlane w = w := by
  have e : ∀ {t : ℝ}, g.den t ≠ 0 → g.onLine t = t → g.r * t ^ 2 + (g.s - g.p) * t - g.q = 0 := fun {t} nt ht => by
    rw [onLine, div_eq_iff nt] at ht; simp only [den] at ht; linarith
  have e1 := e nx hx
  have e2 := e ny hy
  have e3 := e nz hz
  have f1 : g.r * (x + y) + (g.s - g.p) = 0 := mul_left_cancel₀ (sub_ne_zero.2 hxy) (by linear_combination e1 - e2)
  have f2 : g.r * (x + z) + (g.s - g.p) = 0 := mul_left_cancel₀ (sub_ne_zero.2 hxz) (by linear_combination e1 - e3)
  have hr : g.r = 0 := mul_left_cancel₀ (sub_ne_zero.2 hyz) (by linear_combination f1 - f2)
  have hs : g.s = g.p := by rw [hr] at f1; linarith
  have hq : g.q = 0 := by rw [hr, hs] at e1; linarith
  have h := den_ne (g := g) hw
  rw [onPlane, div_eq_iff h, hr, hq, hs]; push_cast; ring

/-- A real Möbius map that exchanges two pairs of points has a fixed point in the half plane. -/
lemma exists_fixed_of_swap {x y : ℝ} (hxy : x ≠ y) (nx : g.den x ≠ 0) (ny : g.den y ≠ 0) (hx : g.onLine x = y) (hy : g.onLine y = x) : ∃ w : ℂ, 0 < w.im ∧ g.onPlane w = w := by
  have e1 : g.p * x + g.q = y * (g.r * x + g.s) := by rw [onLine, div_eq_iff nx] at hx; simpa [den] using hx
  have e2 : g.p * y + g.q = x * (g.r * y + g.s) := by rw [onLine, div_eq_iff ny] at hy; simpa [den] using hy
  have hs : g.s = -g.p := mul_left_cancel₀ (sub_ne_zero.2 hxy) (by linear_combination e1 - e2)
  have hdet := g.det
  rw [hs] at hdet
  have hr : g.r ≠ 0 := fun h => by rw [h] at hdet; nlinarith [sq_nonneg g.p]
  -- the fixed point is `p / r + i / |r|`
  refine ⟨(g.p / g.r : ℝ) + (1 / |g.r| : ℝ) * Complex.I, by simp [hr], ?_⟩
  have h0 : 0 < ((g.p / g.r : ℝ) + (1 / |g.r| : ℝ) * Complex.I : ℂ).im := by simp [hr]
  have h1 := den_ne (g := g) h0
  rw [onPlane, div_eq_iff h1, hs]
  have hrc : (g.r : ℂ) ≠ 0 := by exact_mod_cast hr
  have ha : ((1 / |g.r| : ℝ) : ℂ) ^ 2 = 1 / (g.r : ℂ) ^ 2 := by
    have : (1 / |g.r|) ^ 2 = 1 / g.r ^ 2 := by rw [div_pow, sq_abs, one_pow]
    exact_mod_cast this
  have hd : (g.p : ℂ) * -(g.p : ℂ) - g.q * g.r = 1 := by exact_mod_cast hdet
  set t : ℂ := ((1 / |g.r| : ℝ) : ℂ) with ht
  push_cast
  have hq : (g.q : ℂ) = (-(g.p : ℂ) ^ 2 - 1) / g.r := by field_simp; linear_combination -hd
  rw [hq]
  field_simp
  have ha' : (g.r : ℂ) ^ 2 * t ^ 2 = 1 := by rw [ha]; field_simp
  linear_combination ha' - (g.r : ℂ) ^ 2 * t ^ 2 * Complex.I_sq

end Moebius

namespace Moebius

/-- Composition. -/
def comp (m g : Moebius) : Moebius where
  p := m.p * g.p + m.q * g.r
  q := m.p * g.q + m.q * g.s
  r := m.r * g.p + m.s * g.r
  s := m.r * g.q + m.s * g.s
  det := by linear_combination (g.p * g.s - g.q * g.r) * m.det + g.det

/-- The map that sends `t` to infinity. -/
def send (t : ℝ) : Moebius := ⟨0, -1, 1, -t, by ring⟩

lemma den_send (t x : ℝ) : (send t).den x = x - t := by simp [send, den]; ring

lemma onLine_send (t x : ℝ) : (send t).onLine x = -1 / (x - t) := by
  rw [onLine, den_send]; simp [send]

lemma den_comp {m g : Moebius} {x : ℝ} (hx : g.den x ≠ 0) : (m.comp g).den x = m.den (g.onLine x) * g.den x := by
  rw [den, den, onLine]; simp only [comp]; field_simp; simp only [den]; ring

lemma onLine_comp {m g : Moebius} {x : ℝ} (hx : g.den x ≠ 0) (hm : m.den (g.onLine x) ≠ 0) : (m.comp g).onLine x = m.onLine (g.onLine x) := by
  have h1 : (m.comp g).den x ≠ 0 := by rw [den_comp hx]; exact mul_ne_zero hm hx
  rw [onLine, div_eq_iff h1, den_comp hx, ← mul_assoc, onLine, div_mul_cancel₀ _ hm, onLine]
  simp only [comp]; field_simp; simp only [den]; ring

lemma onPlane_comp {m g : Moebius} {z : ℂ} (hz : 0 < z.im) : (m.comp g).onPlane z = m.onPlane (g.onPlane z) := by
  have h1 := den_ne (g := g) hz
  have h2 := den_ne (g := m) (onPlane_im (g := g) hz)
  have h3 := den_ne (g := m.comp g) hz
  rw [onPlane, onPlane, div_eq_div_iff h3 h2]
  rw [onPlane] at h2 ⊢
  simp only [comp]; push_cast
  field_simp
  ring

lemma continuous_den (g : Moebius) : Continuous g.den := by unfold den; fun_prop

/-- A map without a zero of the denominator in the interval fits. -/
lemma fits_of_ne {g : Moebius} {L : Seg} (h : ∀ x ∈ Icc L.a L.b, g.den x ≠ 0) : g.Fits L := by
  rcases lt_or_gt_of_ne (h L.a (left_mem L)) with h1 | h1
  · right
    intro x hx
    by_contra h2
    obtain ⟨y, hy, hy0⟩ := isPreconnected_Icc.intermediate_value (left_mem L) hx g.continuous_den.continuousOn ⟨h1.le, not_lt.1 h2⟩
    exact h y hy hy0
  · left
    intro x hx
    by_contra h2
    obtain ⟨y, hy, hy0⟩ := isPreconnected_Icc.intermediate_value hx (left_mem L) g.continuous_den.continuousOn ⟨not_lt.1 h2, h1.le⟩
    exact h y hy hy0

end Moebius

/-- Intervals without a common point are apart. -/
lemma apart_of_disjoint {L M : Seg} (h : ∀ x ∈ Icc L.a L.b, x ∉ Icc M.a M.b) : L.Left M ∨ M.Left L := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  have h1' : M.a ≤ L.b := not_lt.1 h1
  have h2' : L.a ≤ M.b := not_lt.1 h2
  exact h (max L.a M.a) ⟨le_max_left _ _, max_le L.lt.le h1'⟩ ⟨le_max_right _ _, max_le h2' M.lt.le⟩

/-- **A Möbius map that keeps a family of intervals**: if it moves one point of an interval of the family into another one, it moves the first interval onto the second. The image of an interval may contain infinity; then it has no point in common with the family. -/
def Keeps (g : Moebius) (𝓛 : Set Seg) : Prop := ∀ L ∈ 𝓛, ∀ M ∈ 𝓛, ∀ x ∈ Icc L.a L.b, g.den x ≠ 0 → g.onLine x ∈ Icc M.a M.b → ∃ h : g.Fits L, Moebius.seg h = M

/-- `g` moves the pair `(L, L')` onto the pair `(M, M')`, in some order. -/
def Moves (g : Moebius) (L L' M M' : Seg) : Prop := ∃ (h : g.Fits L) (h' : g.Fits L'), (Moebius.seg h = M ∧ Moebius.seg h' = M') ∨ (Moebius.seg h = M' ∧ Moebius.seg h' = M)

variable {P : ℂ → ℂ} {𝓛 : Set Seg} {Λ : ℝ} {L L' M M' : Seg}

lemma region_subset_upper : region Λ L L' ⊆ upper := fun _ ⟨_, _, _, h⟩ => h.1

/-- **A point outside the four intervals**: next to an end of the first image. -/
lemma exists_outside {g : Moebius} (hg : Keeps g 𝓛) (hL : L ∈ 𝓛) (hM : M ∈ 𝓛) (hM' : M' ∈ 𝓛) (hLL : ∀ x ∈ Icc L.a L.b, x ∉ Icc L'.a L'.b) :
    ∃ t : ℝ, t ∉ Icc M.a M.b ∧ t ∉ Icc M'.a M'.b ∧ (∀ x ∈ Icc L.a L.b, g.p * x + g.q - t * g.den x ≠ 0) ∧ ∀ x ∈ Icc L'.a L'.b, g.p * x + g.q - t * g.den x ≠ 0 := by
  have hLb := L.lt
  -- one end `e` of `L` is not a pole; `σ` is the side of the image that is outside
  have hpole : g.den L.b ≠ 0 ∨ g.den L.a ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    simp only [Moebius.den] at h1 h2
    have h3 : g.r = 0 := by
      have : g.r * (L.b - L.a) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hLb.ne')
    have h4 : g.s = 0 := by rw [h3] at h1; linarith
    have := g.det
    rw [h3, h4] at this; norm_num at this
  -- the zero set for `L'` does not come near the image of an end of `L`
  have hfar : ∀ e ∈ Icc L.a L.b, g.den e ≠ 0 → ∀ᶠ t in nhds (g.onLine e), ∀ x ∈ Icc L'.a L'.b, g.p * x + g.q - t * g.den x ≠ 0 := by
    intro e he hde
    have hc : Continuous fun q : ℝ × ℝ => g.p * q.2 + g.q - q.1 * g.den q.2 := by unfold Moebius.den; fun_prop
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
    refine (hc.continuousAt (x := (g.onLine e, x))).eventually (isOpen_ne.mem_nhds ?_)
    change g.p * x + g.q - g.onLine e * g.den x ≠ 0
    intro h0
    have hdx : g.den x ≠ 0 := fun h => by
      rw [h, mul_zero, sub_zero] at h0
      have h5 := g.det
      simp only [Moebius.den] at h
      have h6 : g.r * (g.p * x + g.q) = g.p * (g.r * x + g.s) - 1 := by linear_combination -h5
      rw [h0, h] at h6; norm_num at h6
    have h1 : g.onLine x = g.onLine e := by rw [Moebius.onLine, div_eq_iff hdx]; linarith
    have h2 := Moebius.onLine_sub hdx hde
    rw [h1, sub_self, eq_comm, div_eq_zero_iff] at h2
    have h3 : x = e := by rcases h2 with h | h; exacts [sub_eq_zero.1 h, absurd h (mul_ne_zero hdx hde)]
    exact hLL e he (h3 ▸ hx)
  -- a point of the family near the image of an end belongs to the image
  have hoff : ∀ N ∈ 𝓛, ∀ e ∈ Icc L.a L.b, g.den e ≠ 0 → g.onLine e ∉ Icc N.a N.b → ∀ᶠ t in nhds (g.onLine e), t ∉ Icc N.a N.b := fun N _ e _ _ h => isClosed_Icc.isOpen_compl.mem_nhds h
  rcases hpole with hd | hd
  · set e := g.onLine L.b with he
    have hN : ∀ N ∈ 𝓛, ∀ᶠ t in nhdsWithin e (Ioi e), t ∉ Icc N.a N.b := fun N hN => by
      by_cases h : e ∈ Icc N.a N.b
      · obtain ⟨h1, h2⟩ := hg L hL N hN L.b (Moebius.right_mem L) hd h
        have h3 : N.b = e := by rw [← h2]; rfl
        filter_upwards [self_mem_nhdsWithin] with t ht ht'
        have : e < t := ht
        linarith [ht'.2]
      · exact (hoff N hN L.b (Moebius.right_mem L) hd h).filter_mono nhdsWithin_le_nhds
    have hsmall : ∀ᶠ t in nhdsWithin e (Ioi e), |g.r * g.den L.b| * (t - e) < 1 := by
      have hc : Continuous fun t : ℝ => |g.r * g.den L.b| * (t - e) := by fun_prop
      have : ∀ᶠ t in nhds e, |g.r * g.den L.b| * (t - e) < 1 := hc.continuousAt.eventually (gt_mem_nhds (by simp))
      exact this.filter_mono nhdsWithin_le_nhds
    obtain ⟨t, t1, t2, t3, t4, t5⟩ := ((hN M hM).and ((hN M' hM').and (((hfar L.b (Moebius.right_mem L) hd).filter_mono nhdsWithin_le_nhds).and (hsmall.and self_mem_nhdsWithin)))).exists
    have ht : 0 < t - e := sub_pos.2 t5
    refine ⟨t, t1, t2, fun x hx h0 => ?_, t3⟩
    -- `(t - e) (den b)² = (x - b) (1 - r (den b) (t - e))`
    have h1 : e * g.den L.b = g.p * L.b + g.q := by rw [he, Moebius.onLine, div_mul_cancel₀ _ hd]
    have h2 : (t - e) * g.den L.b ^ 2 = (x - L.b) * (1 - g.r * g.den L.b * (t - e)) := by
      have h5 := g.det
      simp only [Moebius.den] at h0 h1 ⊢
      linear_combination (-(g.r * L.b + g.s)) * h0 - (g.r * x + g.s) * h1 + (x - L.b) * h5
    have h3 : 0 < (t - e) * g.den L.b ^ 2 := by positivity
    have h4 : 0 < 1 - g.r * g.den L.b * (t - e) := by
      have := mul_le_mul_of_nonneg_right (le_abs_self (g.r * g.den L.b)) ht.le
      linarith
    rw [h2] at h3
    linarith [pos_of_mul_pos_left h3 h4.le, hx.2]
  · set e := g.onLine L.a with he
    have hN : ∀ N ∈ 𝓛, ∀ᶠ t in nhdsWithin e (Iio e), t ∉ Icc N.a N.b := fun N hN => by
      by_cases h : e ∈ Icc N.a N.b
      · obtain ⟨h1, h2⟩ := hg L hL N hN L.a (Moebius.left_mem L) hd h
        have h3 : N.a = e := by rw [← h2]; rfl
        filter_upwards [self_mem_nhdsWithin] with t ht ht'
        have : t < e := ht
        linarith [ht'.1]
      · exact (hoff N hN L.a (Moebius.left_mem L) hd h).filter_mono nhdsWithin_le_nhds
    have hsmall : ∀ᶠ t in nhdsWithin e (Iio e), |g.r * g.den L.a| * (e - t) < 1 := by
      have hc : Continuous fun t : ℝ => |g.r * g.den L.a| * (e - t) := by fun_prop
      have : ∀ᶠ t in nhds e, |g.r * g.den L.a| * (e - t) < 1 := hc.continuousAt.eventually (gt_mem_nhds (by simp))
      exact this.filter_mono nhdsWithin_le_nhds
    obtain ⟨t, t1, t2, t3, t4, t5⟩ := ((hN M hM).and ((hN M' hM').and (((hfar L.a (Moebius.left_mem L) hd).filter_mono nhdsWithin_le_nhds).and (hsmall.and self_mem_nhdsWithin)))).exists
    have ht : 0 < e - t := sub_pos.2 t5
    refine ⟨t, t1, t2, fun x hx h0 => ?_, t3⟩
    have h1 : e * g.den L.a = g.p * L.a + g.q := by rw [he, Moebius.onLine, div_mul_cancel₀ _ hd]
    have h2 : (e - t) * g.den L.a ^ 2 = (L.a - x) * (1 + g.r * g.den L.a * (e - t)) := by
      have h5 := g.det
      simp only [Moebius.den] at h0 h1 ⊢
      linear_combination (g.r * L.a + g.s) * h0 + (g.r * x + g.s) * h1 - (x - L.a) * h5
    have h3 : 0 < (e - t) * g.den L.a ^ 2 := by positivity
    have h4 : 0 < 1 + g.r * g.den L.a * (e - t) := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le (g.r * g.den L.a)) ht.le
      linarith
    rw [h2] at h3
    linarith [pos_of_mul_pos_left h3 h4.le, hx.1]

/-- **A common coordinate** for two pairs of intervals and a map `g` that keeps the family: `σ` is finite on the second pair, `κ = σ ∘ g` on the first one, and the images are equal or apart. -/
structure Coordinate (g κ σ : Moebius) (𝓛 : Set Seg) (L L' M M' : Seg) : Prop where
  first : κ.Fits L
  first' : κ.Fits L'
  second : σ.Fits M
  second' : σ.Fits M'
  plane : ∀ z ∈ upper, κ.onPlane z = σ.onPlane (g.onPlane z)
  line : ∀ x, g.den x ≠ 0 → κ.den x ≠ 0 → σ.den (g.onLine x) ≠ 0 ∧ κ.onLine x = σ.onLine (g.onLine x)
  apart : ∀ {A B : Seg}, A ∈ 𝓛 → B ∈ 𝓛 → ∀ (hA : κ.Fits A) (hB : σ.Fits B), Apart (Moebius.seg hB) (Moebius.seg hA)
  same : ∀ {A B : Seg}, A ∈ 𝓛 → B ∈ 𝓛 → ∀ (hA : κ.Fits A) (hB : σ.Fits B), Moebius.seg hB = Moebius.seg hA → ∃ h : g.Fits A, Moebius.seg h = B

theorem exists_coordinate {g : Moebius} (hg : Keeps g 𝓛) (hL : L ∈ 𝓛) (hM : M ∈ 𝓛) (hM' : M' ∈ 𝓛) (hLL : L.Left L') : ∃ κ σ : Moebius, Coordinate g κ σ 𝓛 L L' M M' := by
  have dL : ∀ x ∈ Icc L.a L.b, x ∉ Icc L'.a L'.b := fun x hx hx' => by have : L.b < L'.a := hLL; linarith [hx.2, hx'.1]
  obtain ⟨t, t1, t2, t3, t4⟩ := exists_outside hg hL hM hM' dL
  set σ := Moebius.send t with hσ
  set κ := σ.comp g with hκ
  have hden : ∀ x, κ.den x = g.p * x + g.q - t * g.den x := fun x => by simp only [hκ, hσ, Moebius.comp, Moebius.send, Moebius.den]; ring
  have hκL : κ.Fits L := Moebius.fits_of_ne fun x hx => by rw [hden]; exact t3 x hx
  have hκL' : κ.Fits L' := Moebius.fits_of_ne fun x hx => by rw [hden]; exact t4 x hx
  have hσM : σ.Fits M := Moebius.fits_of_ne fun x hx => by rw [hσ, Moebius.den_send]; exact sub_ne_zero.2 fun e => t1 (e ▸ hx)
  have hσM' : σ.Fits M' := Moebius.fits_of_ne fun x hx => by rw [hσ, Moebius.den_send]; exact sub_ne_zero.2 fun e => t2 (e ▸ hx)
  -- a common point of the images
  have hcommon : ∀ {A B : Seg}, A ∈ 𝓛 → B ∈ 𝓛 → ∀ (hA : κ.Fits A) (hB : σ.Fits B), (∃ y, y ∈ Icc (Moebius.seg hA).a (Moebius.seg hA).b ∧ y ∈ Icc (Moebius.seg hB).a (Moebius.seg hB).b) → ∃ h : g.Fits A, Moebius.seg h = B := by
    intro A B hAm hBm hA hB ⟨y, hyA, hyB⟩
    have surj : ∀ {m : Moebius} {C : Seg} (hC : m.Fits C), y ∈ Icc (Moebius.seg hC).a (Moebius.seg hC).b → ∃ x ∈ Icc C.a C.b, m.onLine x = y := by
      intro m C hC hy
      have hc : ContinuousOn m.onLine (Icc C.a C.b) := by
        have h1 : Continuous fun x : ℝ => m.p * x + m.q := by fun_prop
        exact h1.continuousOn.div m.continuous_den.continuousOn fun x hx => hC.ne hx
      exact intermediate_value_Icc C.lt.le hc hy
    obtain ⟨x, hx, hxy⟩ := surj hA hyA
    obtain ⟨x', hx', hxy'⟩ := surj hB hyB
    have hd : g.den x ≠ 0 := by
      intro h0
      -- then the image is `0`, which is no value of `send`
      have h1 := hA.ne hx
      have h2 : κ.onLine x = 0 := by
        rw [Moebius.onLine]
        have : κ.p * x + κ.q = -g.den x := by simp only [hκ, hσ, Moebius.comp, Moebius.send, Moebius.den]; ring
        rw [this, h0, neg_zero, zero_div]
      have h3 : x' - t ≠ 0 := by have := hB.ne hx'; rwa [hσ, Moebius.den_send] at this
      have h4 : -1 / (x' - t) = 0 := by rw [← Moebius.onLine_send, ← hσ, hxy', ← hxy, h2]
      rw [div_eq_zero_iff] at h4
      rcases h4 with h | h
      · norm_num at h
      · exact h3 h
    have hd' : σ.den (g.onLine x) ≠ 0 := by
      have := hA.ne hx
      rw [hκ, Moebius.den_comp hd] at this
      exact left_ne_zero_of_mul this
    rw [hκ, Moebius.onLine_comp hd hd'] at hxy
    have h4 := Moebius.onLine_sub hd' (hB.ne hx')
    rw [hxy, hxy', sub_self, eq_comm, div_eq_zero_iff] at h4
    have h5 : g.onLine x = x' := by rcases h4 with h | h; exacts [sub_eq_zero.1 h, absurd h (mul_ne_zero hd' (hB.ne hx'))]
    exact hg A hAm B hBm x hx hd (h5 ▸ hx')
  -- images are equal or apart
  have hap : ∀ {A B : Seg}, A ∈ 𝓛 → B ∈ 𝓛 → ∀ (hA : κ.Fits A) (hB : σ.Fits B), Apart (Moebius.seg hB) (Moebius.seg hA) := by
    intro A B hAm hBm hA hB
    by_cases h : ∃ y, y ∈ Icc (Moebius.seg hA).a (Moebius.seg hA).b ∧ y ∈ Icc (Moebius.seg hB).a (Moebius.seg hB).b
    · obtain ⟨h1, h2⟩ := hcommon hAm hBm hA hB h
      left
      have hx := fun {x : ℝ} (hx : x ∈ Icc A.a A.b) => h1.ne hx
      have hx' := fun {x : ℝ} (hx : x ∈ Icc A.a A.b) => hB.ne (h2 ▸ Moebius.seg_mem h1 hx)
      refine Seg.ext ?_ ?_
      · change σ.onLine B.a = κ.onLine A.a
        rw [hκ, Moebius.onLine_comp (hx (Moebius.left_mem A)) (hx' (Moebius.left_mem A)), ← h2]; rfl
      · change σ.onLine B.b = κ.onLine A.b
        rw [hκ, Moebius.onLine_comp (hx (Moebius.right_mem A)) (hx' (Moebius.right_mem A)), ← h2]; rfl
    · push Not at h
      exact .inr (apart_of_disjoint fun y hy hy' => h y hy' hy)
  have heq : ∀ {A B : Seg}, A ∈ 𝓛 → B ∈ 𝓛 → ∀ (hA : κ.Fits A) (hB : σ.Fits B), Moebius.seg hB = Moebius.seg hA → ∃ h : g.Fits A, Moebius.seg h = B := fun hA' hB' hA hB e =>
    hcommon hA' hB' hA hB ⟨_, Moebius.left_mem _, e ▸ Moebius.left_mem _⟩
  refine ⟨κ, σ, hκL, hκL', hσM, hσM', fun z hz => Moebius.onPlane_comp hz, fun x hx hκx => ?_, hap, heq⟩
  rw [hκ, Moebius.den_comp hx] at hκx
  have h1 := left_ne_zero_of_mul hκx
  exact ⟨h1, Moebius.onLine_comp hx h1⟩

/-- **If the regions of two pairs meet after a map that keeps the family, the map moves one pair onto the other.** -/
theorem moves_of_meet (hΛ : 1 ≤ Λ) {g : Moebius} (hg : Keeps g 𝓛) (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hM : M ∈ 𝓛) (hM' : M' ∈ 𝓛) (hLL : L.Left L') {z : ℂ} (hz : z ∈ region Λ L L') (hw : g.onPlane z ∈ region Λ M M') : Moves g L L' M M' := by
  obtain ⟨κ, σ, C⟩ := exists_coordinate (L' := L') (M := M) (M' := M') hg hL hM hM' hLL
  have hκL := C.first
  have hκL' := C.first'
  have hσM := C.second
  have hσM' := C.second'
  have e1 := C.plane z (region_subset_upper hz)
  -- compare in the new coordinate
  have key : ∀ {A A' B B' : Seg}, A ∈ 𝓛 → A' ∈ 𝓛 → B ∈ 𝓛 → B' ∈ 𝓛 → ∀ (hA : κ.Fits A) (hA' : κ.Fits A') (hB : σ.Fits B) (hB' : σ.Fits B'), κ.onPlane z ∈ region Λ (Moebius.seg hA) (Moebius.seg hA') → κ.onPlane z ∈ region Λ (Moebius.seg hB) (Moebius.seg hB') →
      (∃ h : g.Fits A, Moebius.seg h = B) ∧ ∃ h : g.Fits A', Moebius.seg h = B' := by
    intro A A' B B' mA mA' mB mB' hA hA' hB hB' h1 h2
    by_contra hne
    refine disjoint_left.1 (regions_disjoint hΛ (C.apart mA mB hA hB) (C.apart mA' mB hA' hB) (C.apart mA mB' hA hB') (C.apart mA' mB' hA' hB') fun e => hne ?_) h2 h1
    exact ⟨C.same mA mB hA hB e.1, C.same mA' mB' hA' hB' e.2⟩
  rcases Moebius.map_region hκL hκL' hz with h1 | h1 <;> rcases Moebius.map_region hσM hσM' hw with h2 | h2 <;> rw [← e1] at h2
  · obtain ⟨⟨a1, a2⟩, b1, b2⟩ := key hL hL' hM hM' hκL hκL' hσM hσM' h1 h2; exact ⟨a1, b1, .inl ⟨a2, b2⟩⟩
  · obtain ⟨⟨a1, a2⟩, b1, b2⟩ := key hL hL' hM' hM hκL hκL' hσM' hσM h1 h2; exact ⟨a1, b1, .inr ⟨a2, b2⟩⟩
  · obtain ⟨⟨b1, b2⟩, a1, a2⟩ := key hL' hL hM hM' hκL' hκL hσM hσM' h1 h2; exact ⟨a1, b1, .inr ⟨a2, b2⟩⟩
  · obtain ⟨⟨b1, b2⟩, a1, a2⟩ := key hL' hL hM' hM hκL' hκL hσM' hσM h1 h2; exact ⟨a1, b1, .inl ⟨a2, b2⟩⟩

/-- **A covering with marked intervals on the line.** The deck transformations are real Möbius maps without fixed points that keep the family of intervals. The family need not contain all intervals over the holes: those that contain infinity are left out. -/
structure MarkedCover (P : ℂ → ℂ) (𝓛 : Set Seg) : Prop where
  holo : DifferentiableOn ℂ P upper
  deck : ∀ z ∈ upper, ∀ w ∈ upper, P z = P w → ∃ g : Moebius, g.onPlane z = w ∧ (∀ v ∈ upper, g.onPlane v = v → ∀ v ∈ upper, g.onPlane v = v) ∧ (∀ v ∈ upper, P (g.onPlane v) = P v) ∧ Keeps g 𝓛

/-- **The regions are embedded.** -/
theorem MarkedCover.injOn_region (hP : MarkedCover P 𝓛) (hΛ : 1 ≤ Λ) (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hLL : L.Left L') : InjOn P (region Λ L L') := by
  intro z hz w hw e
  obtain ⟨g, g1, g2, -, g3⟩ := hP.deck z (region_subset_upper hz) w (region_subset_upper hw) e
  have hl : L.b < L'.a := hLL
  have hab := L.lt
  have hcd := L'.lt
  obtain ⟨h, h', heq | heq⟩ := moves_of_meet hΛ g3 hL hL' hL hL' hLL hz (g1 ▸ hw)
  · -- the pair is fixed, so the map is the identity
    have e1 : g.onLine L.a = L.a := congrArg Seg.a heq.1
    have e2 : g.onLine L.b = L.b := congrArg Seg.b heq.1
    have e3 : g.onLine L'.a = L'.a := congrArg Seg.a heq.2
    rw [← g1]
    exact (Moebius.eq_id_of_fixed hab.ne (by linarith : L.a < L'.a).ne hl.ne (h.ne (Moebius.left_mem L)) (h.ne (Moebius.right_mem L)) (h'.ne (Moebius.left_mem L')) e1 e2 e3 z (region_subset_upper hz)).symm
  · -- the pair is exchanged, so there is a fixed point
    have e1 : g.onLine L'.a = L.a := congrArg Seg.a heq.2
    have e2 : g.onLine L.a = L'.a := congrArg Seg.a heq.1
    obtain ⟨v, hv, hv'⟩ := Moebius.exists_fixed_of_swap (by linarith : L.a < L'.a).ne (h.ne (Moebius.left_mem L)) (h'.ne (Moebius.left_mem L')) e2 e1
    rw [← g1]
    exact (g2 v hv hv' z (region_subset_upper hz)).symm

/-- Two pairs of one class. -/
def SameClass (P : ℂ → ℂ) (L L' M M' : Seg) : Prop := ∃ g : Moebius, (∀ v ∈ upper, P (g.onPlane v) = P v) ∧ Moves g L L' M M'

/-- **The regions of different classes have disjoint images.** -/
theorem MarkedCover.disjoint_image_region (hP : MarkedCover P 𝓛) (hΛ : 1 ≤ Λ) (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hM : M ∈ 𝓛) (hM' : M' ∈ 𝓛) (hLL : L.Left L') (hne : ¬ SameClass P L L' M M') : Disjoint (P '' region Λ L L') (P '' region Λ M M') := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  obtain ⟨g, g1, -, g4, g3⟩ := hP.deck z (region_subset_upper hz) w (region_subset_upper hw) e.symm
  exact hne ⟨g, g4, moves_of_meet hΛ g3 hL hL' hM hM' hLL hz (g1 ▸ hw)⟩

/-- The radii of the half circles of a pair. -/
noncomputable def radii (Λ : ℝ) (L L' : Seg) : Set ℝ := Ioc (4 * Λ * (L'.a - L.b)) (min (L.b - L.a) (L'.b - L'.a) / (16 * Λ))

lemma halfCircle_subset (hΛ : 1 ≤ Λ) (h : L.Left L') {r : ℝ} (hr : r ∈ radii Λ L L') : halfCircle ((L.b + L'.a) / 2) r ⊆ region Λ L L' := fun z hz => by
  refine halfCircle_subset_region hΛ h hr.1.le ?_ ⟨hz.2, hz.1⟩
  have h1 : 0 < r := lt_trans (mul_pos (by positivity) (sub_pos.2 h)) hr.1
  have h2 := (le_div_iff₀ (by positivity)).1 hr.2
  have h3 : 0 < Λ * r := by positivity
  linarith

/-- **The width of a class from below**, by the images of half circles. -/
theorem MarkedCover.le_width (hP : MarkedCover P 𝓛) (hΛ : 1 ≤ Λ) (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hLL : L.Left L') (hwide : 64 * Λ ^ 2 * (L'.a - L.b) < min (L.b - L.a) (L'.b - L'.a)) :
    ENNReal.ofReal (Real.log (min (L.b - L.a) (L'.b - L'.a) / (64 * Λ ^ 2 * (L'.a - L.b))) / π) ≤ width ((fun T => P '' T) '' (halfCircle ((L.b + L'.a) / 2) '' radii Λ L L')) := by
  have hΛ0 : 0 < Λ := by linarith
  have hg : 0 < L'.a - L.b := sub_pos.2 hLL
  set m := min (L.b - L.a) (L'.b - L'.a) with hm
  set u := (L.b + L'.a) / 2 with hu
  set r := 4 * Λ * (L'.a - L.b) with hr
  set R := m / (16 * Λ) with hR
  have hr0 : 0 < r := by positivity
  have hrR : r < R := by rw [hR, lt_div_iff₀ (by positivity)]; rw [hr]; linarith
  have e : m / (64 * Λ ^ 2 * (L'.a - L.b)) = R / r := by rw [hR, hr]; field_simp; ring
  rw [e]
  refine (le_width_halfCircles u hr0 hrR).trans (le_of_eq ?_)
  -- an open neighbourhood of the half circles on which `P` is injective
  set O : Set ℂ := {z | 0 < z.im} ∩ ({z | r < dist z u} ∩ {z | dist z u < 2 * R}) with hO
  have hOo : IsOpen O := (isOpen_lt continuous_const Complex.continuous_im).inter ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))
  have hOr : O ⊆ region Λ L L' := by
    rintro z ⟨h1, h2, h3⟩
    refine halfCircle_subset_region hΛ hLL (le_of_lt h2) ?_ ⟨h1, rfl⟩
    have h4 : dist z (u : ℂ) < 2 * R := h3
    have h5 : 8 * Λ * (2 * R) = m := by rw [hR]; field_simp; ring
    have h6 : 8 * Λ * dist z (u : ℂ) ≤ 8 * Λ * (2 * R) := mul_le_mul_of_nonneg_left h4.le (by positivity)
    rw [h5] at h6; exact h6
  refine (width_eq_of_conformal hOo (hP.holo.mono fun z hz => hz.1) ((hP.injOn_region hΛ hL hL' hLL).mono hOr) ?_).symm
  rintro _ ⟨t, ht, rfl⟩ z ⟨hz1, hz2⟩
  have h6 : dist z (u : ℂ) = t := hz1
  refine ⟨hz2, ?_, ?_⟩
  · change r < dist z u; rw [h6]; exact ht.1
  · change dist z u < 2 * R; rw [h6]
    have := ht.2
    linarith

end MLC.Waves
