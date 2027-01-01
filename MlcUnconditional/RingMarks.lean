import MlcUnconditional.HoleMarks
import MlcUnconditional.LevelCovers

/-!
# From a ring around a hole to its marks

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik's own, no result of Jaswal.

* **`exists_ringEnd_of_ring`**: let `P` be a ring in a bounded plane domain `Y` around a compact hole `K`, given on a strip `{0 < im < a}` and injective up to integer translations, that tends to `K` as `im → 0` and fills the points of `Y` near `K`. Then `K` satisfies the hypothesis of `exists_markedCover`, or the annular cover of `Y` around `K` is a half plane (the case of width `0`).
-/

open Set Filter Topology Metric

namespace MLC.Waves

noncomputable section

theorem exists_ringEnd_of_ring {Y K : Set ℂ} (hY : IsOpen Y) (hYb : Bornology.IsBounded Y) (hK : IsCompact K) (hKne : K.Nonempty) (hKY : Disjoint K Y) {a : ℝ} (ha : 0 < a) {P ℓ : ℂ → ℂ} {c : ℂ} (hP : DifferentiableOn ℂ P (strip a)) (hPm : MapsTo P (strip a) Y)
    (hP1 : ∀ w ∈ strip a, P (w + 1) = P w) (hPi : ∀ w ∈ strip a, ∀ v ∈ strip a, P w = P v → ∃ n : ℤ, v = w + n) (hPK : ∀ ε > 0, ∃ η > 0, ∀ w ∈ strip a, w.im < η → infDist (P w) K < ε) (hcov : ∀ η > 0, ∃ ε > 0, ∀ y ∈ Y, infDist y K < ε → ∃ w ∈ strip a, w.im < η ∧ P w = y) (hc : c ∉ Y)
    (hℓ : ContinuousOn ℓ (strip a)) (hℓe : ∀ w ∈ strip a, Complex.exp (ℓ w) = P w - c) {n : ℤ} (hn : n ≠ 0) (hℓ1 : ∀ w ∈ strip a, ℓ (w + 1) = ℓ w + n * (2 * Real.pi * Complex.I)) :
    (∃ (Q : ℂ → ℂ) (l : ℝ), IsDiscCov Q (ball 0 1) Y ∧ RingEnd (Q ∘ uncayley) Y K l) ∨
      ∃ p f : ℂ → ℂ, IsDiscCov p upper Y ∧ (∀ w ∈ upper, p (w + 1) = p w) ∧ DifferentiableOn ℂ f (strip a) ∧ MapsTo f (strip a) upper ∧ (∀ w ∈ strip a, p (f w) = P w) ∧ ((∀ w ∈ strip a, f (w + 1) = f w + 1) ∨ ∀ w ∈ strip a, f (w + 1) = f w - 1) := by
  obtain ⟨S, p, f, hS, hp, hp1, hf, hfm, hpf, hf1⟩ := Qc.exists_annular_cover_of_ring' hY hYb ha hP hPm hP1 hc hℓ hℓe hn hℓ1
  rcases hS with ⟨h, hah, rfl⟩ | rfl
  swap
  · exact .inr ⟨p, f, hp, hp1, hf, hfm, hpf, hf1⟩
  left
  have hh : 0 < h := ha.trans_le hah
  have hsa : ∀ w : ℂ, w + 1 ∈ strip a ↔ w ∈ strip a := fun w => by simp [strip]
  obtain ⟨k, hk, hk1⟩ : ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ ∀ w ∈ strip a, f (w + 1) = f w + k := by
    rcases hf1 with h1 | h1
    · exact ⟨1, .inl rfl, fun w hw => by rw [h1 w hw]; simp⟩
    · exact ⟨-1, .inr rfl, fun w hw => by rw [h1 w hw]; push_cast; ring⟩
  have hkc : (k : ℂ) ≠ 0 := by rcases hk with h | h <;> rw [h] <;> norm_num
  have hfi : InjOn f (strip a) := fun w hw v hv e => by
    obtain ⟨n, hn⟩ := hPi w hw v hv (by rw [← hpf w hw, ← hpf v hv, e])
    have h1 := (add_int_of_add_one hsa hk1 w hw n).1
    rw [← hn, ← e] at h1
    have h2 : (n : ℂ) * k = 0 := by linear_combination -h1
    have h3 : (n : ℂ) = 0 := (mul_eq_zero.1 h2).resolve_right hkc
    rw [hn, h3, add_zero]
  have D : HoleData h a p f P K Y := ⟨ha, strip_eq_band h ▸ hp.holo.continuousOn, strip_eq_band h ▸ hp.maps, strip_eq_band h ▸ hp1, hf, hfi, strip_eq_band h ▸ hfm, ⟨k, hk, hk1⟩, hpf, hK, hKne, hKY, hPK⟩
  have h0 : (0 : EReal) < h := by exact_mod_cast hh
  rcases D.end_or h0 with hlow | hhigh
  · obtain ⟨Q, l, h1, h2⟩ := exists_ringEnd hh hp hp1 (fun ε hε => by rw [strip_eq_band]; exact D.tends_to_hole hlow ε hε) (fun δ hδ => by rw [strip_eq_band]; exact D.near hlow hcov δ hδ) (by rw [strip_eq_band]; exact D.sep hlow hPi)
    exact ⟨Q, l, h1, h2⟩
  · -- turn the strip over
    set τ : ℂ → ℂ := fun w => -w + (h : ℂ) * Complex.I with hτ
    have hτi : ∀ w, (τ w).im = h - w.im := fun w => by simp [hτ]; ring
    have hττ : ∀ w, τ (τ w) = w := fun w => by simp only [hτ]; ring
    have hτm : ∀ w ∈ strip h, τ w ∈ strip h := fun w hw => ⟨by rw [hτi]; linarith [hw.2], by rw [hτi]; linarith [hw.1]⟩
    have hτb : BijOn τ (strip h) (strip h) := ⟨hτm, fun w _ v _ e => by rw [← hττ w, e, hττ v], fun w hw => ⟨τ w, hτm w hw, hττ w⟩⟩
    have hτd : DifferentiableOn ℂ τ (strip h) := by fun_prop
    have hp' : IsDiscCov (p ∘ τ) (strip h) Y := hp.comp (isDiscCov_of_bijOn (isOpen_strip h) hτd hτb)
    have hp1' : ∀ w ∈ strip h, (p ∘ τ) (w + 1) = (p ∘ τ) w := fun w hw => by
      have h1 : w + 1 ∈ strip h := by simpa [strip] using hw
      have e : τ w = τ (w + 1) + 1 := by simp only [hτ]; ring
      rw [Function.comp_apply, Function.comp_apply, e, hp1 _ (hτm _ h1)]
    have hfm' : MapsTo (τ ∘ f) (strip a) (strip h) := fun w hw => hτm _ (hfm hw)
    have D' : HoleData h a (p ∘ τ) (τ ∘ f) P K Y := ⟨ha, strip_eq_band h ▸ hp'.holo.continuousOn, strip_eq_band h ▸ hp'.maps, strip_eq_band h ▸ hp1', hτd.comp hf hfm, hτb.injOn.comp hfi hfm, strip_eq_band h ▸ hfm',
      ⟨-k, by rcases hk with h | h <;> simp [h], fun w hw => by simp only [Function.comp_apply, hk1 w hw, hτ]; push_cast; ring⟩, fun w hw => by simp only [Function.comp_apply, hττ]; exact hpf w hw, hK, hKne, hKY, hPK⟩
    have hlow : ∀ δ > 0, ∃ η > 0, ∀ w ∈ strip a, w.im < η → ((τ ∘ f) w).im < δ := fun δ hδ => by
      obtain ⟨η, hη, h1⟩ := hhigh (h - δ) (by exact_mod_cast (by linarith : h - δ < h))
      exact ⟨η, hη, fun w hw hwη => by rw [Function.comp_apply, hτi]; linarith [h1 w hw hwη]⟩
    obtain ⟨Q, l, h1, h2⟩ := exists_ringEnd hh hp' hp1' (fun ε hε => by rw [strip_eq_band]; exact D'.tends_to_hole hlow ε hε) (fun δ hδ => by rw [strip_eq_band]; exact D'.near hlow hcov δ hδ) (by rw [strip_eq_band]; exact D'.sep hlow hPi)
    exact ⟨Q, l, h1, h2⟩

end

end MLC.Waves
