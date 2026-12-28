import MlcUnconditional.HalfCircles
import MlcUnconditional.WaveStrip

/-!
# The cores of the classes of arcs of a surface

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal. This is in place of the canonical rectangles of Thurston and Kahn (embedded, disjoint for different classes, with almost the full width of the class).

`MarkedCover P 𝓛`: a holomorphic map `P` of the upper half plane whose points with equal images are moved to each other by real Möbius maps that keep the family `𝓛` of disjoint intervals and have no fixed point (deck transformations). A class of arcs is a pair of different intervals of `𝓛`, up to these maps.

* **`MarkedCover.injOn_region`**: `P` is injective on the region of every pair.
* **`MarkedCover.disjoint_image_region`**: the images of the regions of pairs of different classes are disjoint.
* **`MarkedCover.le_width`**: the images of half circles in the region of a pair have width at least `log (m / (64 Λ² g)) / π`, `g` the gap and `m` the shorter length.

Not proved here: that the universal cover of a plane domain with holes gives a `MarkedCover`.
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

/-- **A covering with marked intervals on the line.** -/
structure MarkedCover (P : ℂ → ℂ) (𝓛 : Set Seg) : Prop where
  holo : DifferentiableOn ℂ P upper
  apart : ∀ L ∈ 𝓛, ∀ M ∈ 𝓛, Apart L M
  deck : ∀ z ∈ upper, ∀ w ∈ upper, P z = P w → ∃ g : Moebius, g.onPlane z = w ∧ (∀ v ∈ upper, g.onPlane v = v → ∀ v ∈ upper, g.onPlane v = v) ∧ (∀ v ∈ upper, P (g.onPlane v) = P v) ∧ ∀ L ∈ 𝓛, ∃ h : g.Fits L, Moebius.seg h ∈ 𝓛

variable {P : ℂ → ℂ} {𝓛 : Set Seg} {Λ : ℝ} {L L' M M' : Seg}

lemma region_subset_upper : region Λ L L' ⊆ upper := fun _ ⟨_, _, _, h⟩ => h.1

/-- **The regions are embedded.** -/
theorem MarkedCover.injOn_region (hP : MarkedCover P 𝓛) (hΛ : 1 ≤ Λ) (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hLL : L.Left L') : InjOn P (region Λ L L') := by
  intro z hz w hw e
  obtain ⟨g, g1, g2, -, g3⟩ := hP.deck z (region_subset_upper hz) w (region_subset_upper hw) e
  obtain ⟨h, hm⟩ := g3 L hL
  obtain ⟨h', hm'⟩ := g3 L' hL'
  have hl : L.b < L'.a := hLL
  have hab := L.lt
  have hcd := L'.lt
  have hz' := Moebius.map_region h h' hz
  rw [g1] at hz'
  rcases hz' with hz' | hz'
  · -- the pair is fixed, so the map is the identity
    have heq : L = Moebius.seg h ∧ L' = Moebius.seg h' := by
      by_contra hne
      exact disjoint_left.1 (regions_disjoint hΛ (hP.apart _ hL _ hm) (hP.apart _ hL _ hm') (hP.apart _ hL' _ hm) (hP.apart _ hL' _ hm') hne) hw hz'
    have e1 : g.onLine L.a = L.a := (congrArg Seg.a heq.1).symm
    have e2 : g.onLine L.b = L.b := (congrArg Seg.b heq.1).symm
    have e3 : g.onLine L'.a = L'.a := (congrArg Seg.a heq.2).symm
    rw [← g1]
    exact (Moebius.eq_id_of_fixed hab.ne (by linarith : L.a < L'.a).ne hl.ne (h.ne (Moebius.left_mem L)) (h.ne (Moebius.right_mem L)) (h'.ne (Moebius.left_mem L')) e1 e2 e3 z (region_subset_upper hz)).symm
  · -- the pair is exchanged, so there is a fixed point
    have heq : L = Moebius.seg h' ∧ L' = Moebius.seg h := by
      by_contra hne
      exact disjoint_left.1 (regions_disjoint hΛ (hP.apart _ hL _ hm') (hP.apart _ hL _ hm) (hP.apart _ hL' _ hm') (hP.apart _ hL' _ hm) hne) hw hz'
    have e1 : g.onLine L'.a = L.a := (congrArg Seg.a heq.1).symm
    have e2 : g.onLine L.a = L'.a := (congrArg Seg.a heq.2).symm
    obtain ⟨v, hv, hv'⟩ := Moebius.exists_fixed_of_swap (by linarith : L.a < L'.a).ne (h.ne (Moebius.left_mem L)) (h'.ne (Moebius.left_mem L')) e2 e1
    rw [← g1]
    exact (g2 v hv hv' z (region_subset_upper hz)).symm

/-- Two pairs of one class. -/
def SameClass (P : ℂ → ℂ) (L L' M M' : Seg) : Prop := ∃ (g : Moebius) (h : g.Fits L) (h' : g.Fits L'), (∀ v ∈ upper, P (g.onPlane v) = P v) ∧ ((Moebius.seg h = M ∧ Moebius.seg h' = M') ∨ (Moebius.seg h = M' ∧ Moebius.seg h' = M))

/-- **The regions of different classes have disjoint images.** -/
theorem MarkedCover.disjoint_image_region (hP : MarkedCover P 𝓛) (hΛ : 1 ≤ Λ) (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hM : M ∈ 𝓛) (hM' : M' ∈ 𝓛) (hne : ¬ SameClass P L L' M M') : Disjoint (P '' region Λ L L') (P '' region Λ M M') := by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  obtain ⟨g, g1, -, g4, g3⟩ := hP.deck z (region_subset_upper hz) w (region_subset_upper hw) e.symm
  obtain ⟨h, hm⟩ := g3 L hL
  obtain ⟨h', hm'⟩ := g3 L' hL'
  have hz' := Moebius.map_region h h' hz
  rw [g1] at hz'
  rcases hz' with hz' | hz'
  · refine disjoint_left.1 (regions_disjoint hΛ (hP.apart _ hM _ hm) (hP.apart _ hM _ hm') (hP.apart _ hM' _ hm) (hP.apart _ hM' _ hm') fun e => hne ?_) hw hz'
    exact ⟨g, h, h', g4, .inl ⟨e.1.symm, e.2.symm⟩⟩
  · refine disjoint_left.1 (regions_disjoint hΛ (hP.apart _ hM _ hm') (hP.apart _ hM _ hm) (hP.apart _ hM' _ hm') (hP.apart _ hM' _ hm) fun e => hne ?_) hw hz'
    exact ⟨g, h, h', g4, .inr ⟨e.2.symm, e.1.symm⟩⟩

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
