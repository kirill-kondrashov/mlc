import Mlc.Foundations.FDynPuzzle

/-!
# The ray datum from a periodic ray landing at a fixed point

`RayData` asks for finitely many rays, whose angles are permuted by doubling, landing at a fixed point
`α`. The rays of one cycle of doubling land at `α` as soon as one of them does, because the image of a
ray landing at a point lands at the image of the point (`IsInvBottcher.tendsto_iterate_extRay`) and
`f α = α`. So the whole datum is produced by a single periodic angle landing at a fixed point:

* `RayData.ofPeriodicLanding`: the datum of the cycle of a periodic rational angle `q` whose ray lands
  at a fixed point `α`.
* `exists_rayData`: for every `c ∈ M` there is a datum with `Θ ∋ 0`: the ray of angle `0` is fixed by
  doubling and lands at a fixed point of `f` (the point `β`). This datum has one ray, so it cuts the
  disc into one piece at depth `0`; it is the unconditional datum.

By hand, what is not here: the datum with `q ≥ 2` rays at the fixed point `α` for `c` outside the
main cardioid. That needs a periodic angle `q ≠ 0` of period `p` whose ray lands at a *fixed* point,
which is the Douady–Hubbard theorem for the limbs of the Mandelbrot set. It uses the classification of
the landing points (repelling or parabolic), the snail lemma or the hyperbolic metric, and the
existence of a ray landing at `α`.
-/

open Complex Filter Topology Set
open scoped ENNReal

namespace MLC.Quadratic

noncomputable section

lemma tendsto_mul_nhdsWithin_pos {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ => a * s) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun s : ℝ => a * s) (𝓝 0) (𝓝 (a * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have : (0 : ℝ) < s := hs
    show (0 : ℝ) < a * s
    positivity

/-- **The image of a landing ray lands at the image.** If the ray of angle `θ` lands at `z`, the
ray of angle `θ' = 2^k θ + m` lands at `f^k z`. -/
theorem IsInvBottcher.tendsto_extRay_of_iterate {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    {θ θ' : ℝ} (k : ℕ) (m : ℤ) (hθ' : θ' = 2 ^ k * θ + m) {z : ℂ}
    (hz : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 z)) :
    Tendsto (extRay ψ θ') (𝓝[>] 0) (𝓝 ((fc c)^[k] z)) := by
  have h1 := h.tendsto_iterate_extRay k m hθ' hz
  have h2 := h1.comp (tendsto_mul_nhdsWithin_pos (a := ((2 : ℝ) ^ k)⁻¹) (by positivity))
  refine h2.congr fun s => ?_
  simp only [Function.comp]
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Doubling modulo `1` of a rational. -/
lemma exists_int_fract_double (r : ℚ) :
    ∃ m : ℤ, ((Int.fract (2 * r) : ℚ) : ℝ) = 2 * ((Int.fract r : ℚ) : ℝ) + m := by
  refine ⟨2 * ⌊r⌋ - ⌊2 * r⌋, ?_⟩
  have : Int.fract (2 * r) = 2 * Int.fract r + ((2 * ⌊r⌋ - ⌊2 * r⌋ : ℤ) : ℚ) := by
    simp only [Int.fract]; push_cast; ring
  rw [this]; push_cast; ring

/-- The cycle of a periodic angle. -/
def cycleAngles (q : ℚ) (p : ℕ) : Finset ℚ :=
  (Finset.range p).image fun k => Int.fract ((2 : ℚ) ^ k * q)

lemma mem_cycleAngles {q : ℚ} {p : ℕ} {θ : ℚ} :
    θ ∈ cycleAngles q p ↔ ∃ k < p, θ = Int.fract ((2 : ℚ) ^ k * q) := by
  unfold cycleAngles
  simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨k, hk, e⟩ => ⟨k, hk, e.symm⟩, fun ⟨k, hk, e⟩ => ⟨k, hk, e.symm⟩⟩

/-- **The ray datum of the cycle of a periodic angle whose ray lands at a fixed point.** -/
def RayData.ofPeriodicLanding {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) {q : ℚ} {p : ℕ}
    (hp : 1 ≤ p) {m : ℤ} (hm : (2 : ℚ) ^ p * q = q + m) {α : ℂ} (hα : fc c α = α)
    (hl : Tendsto (extRay ψ (q : ℝ)) (𝓝[>] 0) (𝓝 α)) : RayData c ψ where
  α := α
  fixed := hα
  Θ := cycleAngles q p
  nonempty := ⟨Int.fract ((2 : ℚ) ^ 0 * q), mem_cycleAngles.2 ⟨0, hp, rfl⟩⟩
  land := by
    intro θ hθ
    obtain ⟨k, hk, rfl⟩ := mem_cycleAngles.1 hθ
    have hfix : (fc c)^[k] α = α := Function.iterate_fixed hα k
    have hcast : (((Int.fract ((2 : ℚ) ^ k * q) : ℚ)) : ℝ) = 2 ^ k * (q : ℝ) + ((-⌊(2 : ℚ) ^ k * q⌋ : ℤ) : ℝ) := by
      simp only [Int.fract]; push_cast; ring
    have := h.tendsto_extRay_of_iterate k (-⌊(2 : ℚ) ^ k * q⌋) hcast hl
    rwa [hfix] at this
  doubling := by
    intro θ hθ
    obtain ⟨k, hk, rfl⟩ := mem_cycleAngles.1 hθ
    obtain ⟨m', hm'⟩ := exists_int_fract_double ((2 : ℚ) ^ k * q)
    refine ⟨Int.fract (2 * ((2 : ℚ) ^ k * q)), ?_, m', hm'⟩
    rw [mem_cycleAngles]
    by_cases hk1 : k + 1 < p
    · exact ⟨k + 1, hk1, by rw [pow_succ]; ring_nf⟩
    · have hkp : k + 1 = p := by omega
      refine ⟨0, hp, ?_⟩
      have e : 2 * ((2 : ℚ) ^ k * q) = q + m := by rw [← hm, ← hkp, pow_succ]; ring
      rw [e, pow_zero, one_mul, Int.fract_add_intCast]

/-- **A periodic ray landing at a fixed point gives a ray datum** whose angles are the cycle of the
angle: every ray of the cycle lands at the same fixed point. -/
theorem exists_rayData_of_periodic_landing {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) {q : ℚ}
    {p : ℕ} (hp : 1 ≤ p) {m : ℤ} (hm : (2 : ℚ) ^ p * q = q + m) {α : ℂ} (hα : fc c α = α)
    (hl : Tendsto (extRay ψ (q : ℝ)) (𝓝[>] 0) (𝓝 α)) :
    ∃ d : RayData c ψ, d.α = α ∧ d.Θ = cycleAngles q p :=
  ⟨RayData.ofPeriodicLanding h hp hm hα hl, rfl, rfl⟩

/-- **The unconditional ray datum: the ray of angle `0` and the fixed point `β`.** For every
`c ∈ M` there are an inverse Böttcher coordinate `ψ` and a ray datum with `0 ∈ Θ`. -/
theorem exists_rayData {c : ℂ} (hc : c ∈ MandelbrotSet) :
    ∃ (ψ : ℂ → ℂ) (_ : IsInvBottcher c ψ) (d : RayData c ψ), (0 : ℚ) ∈ d.Θ := by
  obtain ⟨ψ, h⟩ := exists_isInvBottcher hc
  obtain ⟨z, hz, hfix⟩ := h.extRay_lands_periodic 0 (p := 1) le_rfl (m := 0) (by simp)
  have hfix' : fc c z = z := by simpa using hfix
  refine ⟨ψ, h, RayData.ofPeriodicLanding h (q := 0) (p := 1) le_rfl (m := 0) (by simp) hfix'
    (by simpa using hz), ?_⟩
  show (0 : ℚ) ∈ cycleAngles 0 1
  exact mem_cycleAngles.2 ⟨0, by omega, by simp⟩

end

end MLC.Quadratic
