import Mlc.Foundations.FDynOneOrbit

/-!
# The rays at a cycle are at most two orbits of the doubling

Combinatorics of finite sets of angles, continued from `FDynOneOrbit.lean` (Milnor, *Periodic orbits, external rays and the Mandelbrot set*,
<https://arxiv.org/abs/math/9905169>, Lemma 2.7; the proof here is another one). Now the angles may be fixed by the first return.

**`GapPortrait.two_orbits`: if there are at least two angles at each point, two of any three angles are in one orbit of the doubling modulo `1`.**
**`RayPortrait.two_angles`: if all angles are fixed by the first return, there are at most two angles at each point.**

Proof. Take the shortest gaps `S₁`, `S₂`, `S₃` that start at the three orbits. Each is the image of the gap longer than `1/2` at a point `v_i`; if two of
the `v_i` are equal, the two orbits are equal (`RayPortrait.long_unique`). Let the complement of the long gap at `v₁` be the longest of the three. Then `S₂`
contains the angles at `f v₁` (`RayPortrait.length_lt`). The gap that starts there at an angle of the second orbit is not shorter than `S₂`, so it
contains the complement of `S₂`, and it is longer than `1/2` (`GapPortrait.exists_long`). The same holds for the third orbit, and only one gap at `f v₁` is
longer than `1/2`.
-/

namespace MLC.Quadratic

variable {P : Type*} {f : P → P} {S : Set P} {A : P → Set ℝ} {n N : ℕ}

namespace RayPortrait

variable (h : RayPortrait f S A n N)
include h

/-- If there are two angles at one point, there are two at each point. -/
lemma gapPortrait {w : P} (hw : w ∈ S) {θ θ' : ℝ} (hθ : θ ∈ A w) (hθ' : θ' ∈ A w) (hne : ∀ m : ℤ, θ' ≠ θ + m) : GapPortrait f S A n N := by
  refine ⟨h, fun w' hw' t ht => ?_⟩
  obtain ⟨i, rfl⟩ := h.reach w hw w' hw'
  have p := h.pow_mem hw hθ i
  have p' := h.pow_mem hw hθ' i
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ A (f^[i] w), ∀ m : ℤ, s ≠ t + m := by
    by_contra hno
    push Not at hno
    obtain ⟨m, hm⟩ := hno _ p
    obtain ⟨m', hm'⟩ := hno _ p'
    obtain ⟨j, hj⟩ := h.period_mul hθ i
    obtain ⟨j', hj'⟩ := h.period_mul hθ' i
    obtain ⟨k, hk⟩ : ∃ k, N * i = k + i := ⟨N * i - i, by have := Nat.le_mul_of_pos_left i h.pos; omega⟩
    rw [hk, pow_add] at hj hj'
    refine hne (2 ^ k * (m' - m) - j' + j) ?_
    push_cast
    linear_combination (2 : ℝ) ^ k * hm' - (2 : ℝ) ^ k * hm + hj - hj'
  refine ⟨_, h.sub_int hs ⌊s - t⌋, lt_of_le_of_ne (by linarith [Int.floor_le (s - t)]) fun e => hst ⌊s - t⌋ (by linarith), ?_⟩
  linarith [Int.lt_floor_add_one (s - t)]

end RayPortrait

namespace GapPortrait

variable (h : GapPortrait f S A n N)
include h

/-- Let `(2a, 2b - 1)` be the shortest gap of the orbit of `φ`, the image of the gap `(a, b)` at `v'`. If the short arc at `v'` is not longer than the
short arc at `v`, the gap at `f v` that starts at an angle of the orbit of `φ` is longer than `1/2`. -/
lemma exists_long {v v' w : P} (hv : v ∈ S) (hv' : v' ∈ S) (hne : v ≠ v') (hw : w ∈ S) {φ : ℝ} (hφ : φ ∈ A w) {a b a₁ b₁ : ℝ}
    (hg : IsGap (A v') a b) (h1 : 1 / 2 < b - a) (h2 : b < a + 1) (hg₁ : IsGap (A v) a₁ b₁) (h1₁ : 1 / 2 < b₁ - a₁) (h2₁ : b₁ < a₁ + 1)
    (hmin : ∀ (i : ℕ) (m : ℤ) (y : ℝ), IsGap (A (f^[i] w)) (2 ^ i * φ + m) y → 2 * (b - a) - 1 ≤ y - (2 ^ i * φ + m))
    (hle : a + 1 - b ≤ a₁ + 1 - b₁) : ∃ (r : ℕ) (k : ℤ) (y : ℝ), IsGap (A (f v)) (2 ^ r * φ + k) y ∧ 1 / 2 < y - (2 ^ r * φ + k) := by
  have hS := h.maps v hv
  have hg2 := h.gap_long hv' hg h1
  obtain ⟨m, h3, h4⟩ : ∃ m : ℤ, 2 * a < 2 * a₁ + m ∧ 2 * a₁ + m < 2 * b - 1 := by
    by_contra hno
    push Not at hno
    exact absurd (h.length_lt hv' hv hne.symm hg hg₁ h1 h1₁ h2 h2₁ hg₁.1 fun m g1 => not_lt.2 (hno m g1)) (not_lt.2 hle)
  have hall := h.unlinked _ (h.maps v' hv') _ hS (fun e => hne (h.inj v' hv' v hv e).symm) _ hg2.1 _ hg2.2.1 (by linarith) _
    (h.add_int _ _ (h.double v hv _ hg₁.1) m) h3 h4
  obtain ⟨r, hr⟩ := h.reach w hw _ hS
  have p0 := h.pow_mem hw hφ r
  rw [hr] at p0
  obtain ⟨k, a1, a2⟩ := hall _ p0
  obtain ⟨y, hy, -⟩ := h.exists_gap hS (h.add_int _ _ p0 k)
  have h5 := hmin r k y (by rw [hr]; exact hy)
  obtain ⟨k', b1, b2⟩ := hall _ hy.2.1
  have h6 : (k' : ℝ) < 0 := by linarith
  have h6' : k' < 0 := by exact_mod_cast h6
  have h7 : (k' : ℝ) ≤ -1 := by exact_mod_cast (by omega : k' ≤ -1)
  exact ⟨r, k, y, hy, by linarith⟩

/-- **Two of any three angles are in one orbit of the doubling.** -/
theorem two_orbits {w₁ w₂ w₃ : P} (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) (hw₃ : w₃ ∈ S) {θ₁ θ₂ θ₃ : ℝ} (hθ₁ : θ₁ ∈ A w₁) (hθ₂ : θ₂ ∈ A w₂) (hθ₃ : θ₃ ∈ A w₃) :
    (∃ (j : ℕ) (m : ℤ), θ₂ = 2 ^ j * θ₁ + m) ∨ (∃ (j : ℕ) (m : ℤ), θ₃ = 2 ^ j * θ₁ + m) ∨ ∃ (j : ℕ) (m : ℤ), θ₃ = 2 ^ j * θ₂ + m := by
  obtain ⟨k₁, b₁, g₁, l₁, u₁, m₁⟩ := h.exists_shortest hw₁ hθ₁
  obtain ⟨k₂, b₂, g₂, l₂, u₂, m₂⟩ := h.exists_shortest hw₂ hθ₂
  obtain ⟨k₃, b₃, g₃, l₃, u₃, m₃⟩ := h.exists_shortest hw₃ hθ₃
  have v₁ := h.iterate_mem hw₁ k₁
  have v₂ := h.iterate_mem hw₂ k₂
  have v₃ := h.iterate_mem hw₃ k₃
  -- two long gaps at one point
  have key : ∀ {v w' : P} {θ φ : ℝ} {r r' : ℕ} {k k' : ℤ} {y y' : ℝ}, φ ∈ A w' → IsGap (A v) (2 ^ r * θ + k) y → IsGap (A v) (2 ^ r' * φ + k') y' →
      1 / 2 < y - (2 ^ r * θ + k) → 1 / 2 < y' - (2 ^ r' * φ + k') → ∃ (j : ℕ) (m : ℤ), φ = 2 ^ j * θ + m := by
    intro v w' θ φ r r' k k' y y' hφ G G' q q'
    obtain ⟨m, hm⟩ := h.long_unique G G' q q'
    exact h.orbit_of_meet hφ (k := r) (l := r') (m := m + k - k') (by push_cast; linear_combination hm)
  have key0 : ∀ {v v' w' : P} {θ φ : ℝ} {r r' : ℕ} {y y' : ℝ}, v = v' → φ ∈ A w' → IsGap (A v) (2 ^ r * θ) y → IsGap (A v') (2 ^ r' * φ) y' →
      1 / 2 < y - 2 ^ r * θ → 1 / 2 < y' - 2 ^ r' * φ → ∃ (j : ℕ) (m : ℤ), φ = 2 ^ j * θ + m := fun e hφ G G' q q' => by
    subst e
    exact key (k := 0) (k' := 0) hφ (by simpa using G) (by simpa using G') (by simpa using q) (by simpa using q')
  by_cases e₁₂ : f^[k₁] w₁ = f^[k₂] w₂
  · exact Or.inl (key0 e₁₂ hθ₂ g₁ g₂ l₁ l₂)
  by_cases e₁₃ : f^[k₁] w₁ = f^[k₃] w₃
  · exact Or.inr (Or.inl (key0 e₁₃ hθ₃ g₁ g₃ l₁ l₃))
  by_cases e₂₃ : f^[k₂] w₂ = f^[k₃] w₃
  · exact Or.inr (Or.inr (key0 e₂₃ hθ₃ g₂ g₃ l₂ l₃))
  -- the longest short arc
  have c₁ : 2 ^ k₂ * θ₂ + 1 - b₂ ≤ 2 ^ k₁ * θ₁ + 1 - b₁ → 2 ^ k₃ * θ₃ + 1 - b₃ ≤ 2 ^ k₁ * θ₁ + 1 - b₁ → ∃ (j : ℕ) (m : ℤ), θ₃ = 2 ^ j * θ₂ + m :=
    fun q q' => by
      obtain ⟨r, k, y, G, Q⟩ := h.exists_long v₁ v₂ e₁₂ hw₂ hθ₂ g₂ l₂ u₂ g₁ l₁ u₁ m₂ q
      obtain ⟨r', k', y', G', Q'⟩ := h.exists_long v₁ v₃ e₁₃ hw₃ hθ₃ g₃ l₃ u₃ g₁ l₁ u₁ m₃ q'
      exact key hθ₃ G G' Q Q'
  have c₂ : 2 ^ k₁ * θ₁ + 1 - b₁ ≤ 2 ^ k₂ * θ₂ + 1 - b₂ → 2 ^ k₃ * θ₃ + 1 - b₃ ≤ 2 ^ k₂ * θ₂ + 1 - b₂ → ∃ (j : ℕ) (m : ℤ), θ₃ = 2 ^ j * θ₁ + m :=
    fun q q' => by
      obtain ⟨r, k, y, G, Q⟩ := h.exists_long v₂ v₁ (Ne.symm e₁₂) hw₁ hθ₁ g₁ l₁ u₁ g₂ l₂ u₂ m₁ q
      obtain ⟨r', k', y', G', Q'⟩ := h.exists_long v₂ v₃ e₂₃ hw₃ hθ₃ g₃ l₃ u₃ g₂ l₂ u₂ m₃ q'
      exact key hθ₃ G G' Q Q'
  have c₃ : 2 ^ k₁ * θ₁ + 1 - b₁ ≤ 2 ^ k₃ * θ₃ + 1 - b₃ → 2 ^ k₂ * θ₂ + 1 - b₂ ≤ 2 ^ k₃ * θ₃ + 1 - b₃ → ∃ (j : ℕ) (m : ℤ), θ₂ = 2 ^ j * θ₁ + m :=
    fun q q' => by
      obtain ⟨r, k, y, G, Q⟩ := h.exists_long v₃ v₁ (Ne.symm e₁₃) hw₁ hθ₁ g₁ l₁ u₁ g₃ l₃ u₃ m₁ q
      obtain ⟨r', k', y', G', Q'⟩ := h.exists_long v₃ v₂ (Ne.symm e₂₃) hw₂ hθ₂ g₂ l₂ u₂ g₃ l₃ u₃ m₂ q'
      exact key hθ₂ G G' Q Q'
  rcases le_total (2 ^ k₁ * θ₁ + 1 - b₁) (2 ^ k₂ * θ₂ + 1 - b₂) with q | q
  · rcases le_total (2 ^ k₂ * θ₂ + 1 - b₂) (2 ^ k₃ * θ₃ + 1 - b₃) with q' | q'
    · exact Or.inl (c₃ (q.trans q') q')
    · exact Or.inr (Or.inl (c₂ q q'))
  · rcases le_total (2 ^ k₁ * θ₁ + 1 - b₁) (2 ^ k₃ * θ₃ + 1 - b₃) with q' | q'
    · exact Or.inl (c₃ q' (q.trans q'))
    · exact Or.inr (Or.inr (c₁ q q'))

end GapPortrait

/-- **If all angles are fixed by the first return, there are at most two angles at each point.** -/
theorem RayPortrait.two_angles (h : RayPortrait f S A n n) {w : P} (hw : w ∈ S) (hex : ∀ i : ℕ, f^[i] w = w → n ∣ i) {θ₁ θ₂ θ₃ : ℝ}
    (hθ₁ : θ₁ ∈ A w) (hθ₂ : θ₂ ∈ A w) (hθ₃ : θ₃ ∈ A w) : (∃ m : ℤ, θ₂ = θ₁ + m) ∨ (∃ m : ℤ, θ₃ = θ₁ + m) ∨ ∃ m : ℤ, θ₃ = θ₂ + m := by
  by_cases hne : ∃ m : ℤ, θ₂ = θ₁ + m
  · exact Or.inl hne
  push Not at hne
  -- angles at one point in one orbit are equal
  have key : ∀ {θ φ : ℝ}, θ ∈ A w → φ ∈ A w → (∃ (j : ℕ) (m : ℤ), φ = 2 ^ j * θ + m) → ∃ m : ℤ, φ = θ + m := fun {θ φ} hθ hφ ⟨j, m, e⟩ => by
    have h1 : 2 ^ j * θ ∈ A w := by have := h.sub_int hφ m; rwa [e, add_sub_cancel_right] at this
    have h2 : f^[j] w = w := by
      by_contra h3
      exact h.disj _ (h.iterate_mem hw j) w hw h3 _ (h.pow_mem hw hθ j) h1
    obtain ⟨i, rfl⟩ := hex j h2
    obtain ⟨l, hl⟩ := h.period_mul hθ i
    exact ⟨l + m, by rw [e, hl]; push_cast; ring⟩
  rcases (h.gapPortrait hw hθ₁ hθ₂ hne).two_orbits hw hw hw hθ₁ hθ₂ hθ₃ with e | e | e
  · exact Or.inl (key hθ₁ hθ₂ e)
  · exact Or.inr (Or.inl (key hθ₁ hθ₃ e))
  · exact Or.inr (Or.inr (key hθ₂ hθ₃ e))

end MLC.Quadratic
