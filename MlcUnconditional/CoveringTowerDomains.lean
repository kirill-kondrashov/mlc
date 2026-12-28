import MlcUnconditional.CoveringTower
import MlcUnconditional.CoveringDomains

/-!
# Both laws in one step, for domains conformal to the disc

For stages 7 and 11 of `docs/plans/bounded_satellites.md`; Theorem "Both laws in one step" of `docs/independent`, Section 6. No code of Kurik, no result of Jaswal.

* `Discs`: a sequence of domains `V 0 → V 1 → ⋯ → V m` conformal to the disc with proper maps of degree at most two, for instance `V k = g^{-(m-k)}(D₀)` for a quadratic-like map `g`; and open pieces `U k a ⊆ V k`.
* **`exists_tests_domains`**: `∑ E(h a) ≤ C (p + B √((E(v) + ∑ E(β a)) (E(v) + m)))` with an absolute constant `C`. The degree `2 ^ m` of the whole map does not enter; `B` bounds the degree on the pieces.
-/

open Set MeasureTheory Complex Metric
open scoped ENNReal

namespace MLC.Covering

open Waves MLC.Foundations.Riem

lemma HasGain.mono {f : ℂ → ℂ} {N N' : ℝ≥0∞} (h : HasGain f N) (hN : N ≤ N') : HasGain f N' := by
  obtain ⟨g, h1, h2, h3⟩ := h.gain
  exact ⟨h.holo, g, h1, h2.trans hN, h3⟩

/-- Proper maps of degree at most two between domains conformal to the disc, with open pieces. -/
structure Discs {ι : Type*} (m : ℕ) (V : ℕ → Set ℂ) (φ : ℕ → ℂ → ℂ) (g : ℕ → ℂ → ℂ) (U : ℕ → ι → Set ℂ) (d : ℕ → ι → ℕ) : Prop where
  openV : ∀ k ≤ m, IsOpen (V k)
  conf : ∀ k ≤ m, IsConformalOntoDisc (V k) (φ k)
  holo : ∀ k < m, DifferentiableOn ℂ (g k) (V k)
  mapsV : ∀ k < m, MapsTo (g k) (V k) (V (k + 1))
  properV : ∀ k < m, ∀ K ⊆ V (k + 1), IsCompact K → IsCompact (V k ∩ g k ⁻¹' K)
  two : ∀ k < m, ∀ w : ℂ, {z | z ∈ V k ∧ g k z = w}.encard ≤ (2 : ℕ)
  openU : ∀ k ≤ m, ∀ a, IsOpen (U k a)
  sub : ∀ k ≤ m, ∀ a, U k a ⊆ V k
  maps : ∀ k < m, ∀ a, MapsTo (g k) (U k a) (U (k + 1) a)
  proper : ∀ k < m, ∀ a, ∀ K ⊆ U (k + 1) a, IsCompact K → IsCompact (U k a ∩ g k ⁻¹' K)
  deg : ∀ k < m, ∀ a, ∀ w : ℂ, {z | z ∈ U k a ∧ g k z = w}.encard ≤ d k a
  disj : ∀ a b, a ≠ b → Disjoint (U m a) (U m b)

/-- The tower in the half plane. -/
theorem Discs.exists_tower {ι : Type*} {m : ℕ} {V : ℕ → Set ℂ} {φ : ℕ → ℂ → ℂ} {g : ℕ → ℂ → ℂ} {U : ℕ → ι → Set ℂ} {d : ℕ → ι → ℕ} (D : Discs m V φ g U d) :
    ∃ (Φ Ψ f : ℕ → ℂ → ℂ), (∀ k ≤ m, Iso (V k) upper (Φ k) (Ψ k)) ∧ (∀ k < m, ∀ z ∈ V k, f k (Φ k z) = Φ (k + 1) (g k z)) ∧ Tower m f 57 (fun k a => Φ k '' U k a) d := by
  have h1 : ∀ k, ∃ Φ Ψ : ℂ → ℂ, k ≤ m → Iso (V k) upper Φ Ψ ∧ (∀ z ∈ V k, Φ z = cayley 1 (φ k z)) ∧ ∀ w ∈ upper, φ k (Ψ w) = uncayley w := fun k => by
    by_cases hk : k ≤ m
    · obtain ⟨Φ, Ψ, h⟩ := exists_iso (D.openV k hk) (D.conf k hk); exact ⟨Φ, Ψ, fun _ => h⟩
    · exact ⟨id, id, fun h => absurd h hk⟩
  choose Φ Ψ h1 using h1
  have h2 : ∀ k, ∃ f : ℂ → ℂ, k < m → HasGain f 57 ∧ ∀ z ∈ upper, f z = Φ (k + 1) (g k (Ψ k z)) := fun k => by
    by_cases hk : k < m
    · obtain ⟨κ, _, a, b, c, ξ, ha, hc, hpos, hcard, hform⟩ := exists_ratMap_coord (D.conf k hk.le) (D.conf (k + 1) hk) (D.holo k hk) (D.mapsV k hk) (D.properV k hk) (D.two k hk) (h1 k hk.le).1 (h1 k hk.le).2.2 (h1 (k + 1) hk).1 (h1 (k + 1) hk).2.1
      refine ⟨ratMap a b c ξ, fun _ => ⟨(hasGain_ratMap ha hc hpos).mono ?_, hform⟩⟩
      have h3 : (Fintype.card κ : ℝ≥0∞) ≤ 2 := by exact_mod_cast hcard
      calc ((Fintype.card κ : ℝ≥0∞) + 1) ^ 2 * ENNReal.ofReal (2 * Real.pi) ≤ (2 + 1) ^ 2 * ENNReal.ofReal (19 / 3) := by
            gcongr
            linarith [Real.pi_lt_d2]
        _ = 57 := by
            rw [show ((2 : ℝ≥0∞) + 1) ^ 2 = ENNReal.ofReal 9 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    · exact ⟨id, fun h => absurd h hk⟩
  choose f h2 using h2
  have hI := fun k hk => (h1 k hk).1
  have hf : ∀ k < m, ∀ z ∈ V k, f k (Φ k z) = Φ (k + 1) (g k z) := fun k hk z hz => by rw [(h2 k hk).2 _ ((hI k hk.le).maps hz), (hI k hk.le).left z hz]
  refine ⟨Φ, Ψ, f, hI, hf, fun k hk => (h2 k hk).1, fun k hk a => ?_, fun k hk a => ?_, fun k hk a => ?_, fun k hk a K hKU hK => ?_, fun k hk a w => ?_, fun a b hab => ?_⟩
  · have e : Φ k '' U k a = upper ∩ Ψ k ⁻¹' U k a := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨(hI k hk).maps (D.sub k hk a hy), by rw [mem_preimage, (hI k hk).left y (D.sub k hk a hy)]; exact hy⟩
      · rintro ⟨hz, hzU⟩; exact ⟨_, hzU, (hI k hk).right z hz⟩
    show IsOpen (Φ k '' U k a)
    rw [e]; exact (hI k hk).holo'.continuousOn.isOpen_inter_preimage isOpen_upper (D.openU k hk a)
  · rintro _ ⟨y, hy, rfl⟩; exact (hI k hk).maps (D.sub k hk a hy)
  · rintro _ ⟨y, hy, rfl⟩; exact ⟨g k y, D.maps k hk a hy, (hf k hk y (D.sub k hk.le a hy)).symm⟩
  · have hKu : K ⊆ upper := hKU.trans (by rintro _ ⟨y, hy, rfl⟩; exact (hI _ hk).maps (D.sub _ hk a hy))
    have hK' : IsCompact (Ψ (k + 1) '' K) := hK.image_of_continuousOn ((hI _ hk).holo'.continuousOn.mono hKu)
    have hK'U : Ψ (k + 1) '' K ⊆ U (k + 1) a := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y, hy, e⟩ := hKU hz
      have e' : Φ (k + 1) y = z := e
      rw [← e', (hI _ hk).left y (D.sub _ hk a hy)]; exact hy
    have h3 := (D.proper k hk a _ hK'U hK').image_of_continuousOn ((hI k hk.le).holo.continuousOn.mono (inter_subset_left.trans (D.sub k hk.le a)))
    convert h3 using 1
    ext z; constructor
    · rintro ⟨⟨y, hy, rfl⟩, hz⟩
      have hz' : f k (Φ k y) ∈ K := hz
      rw [hf k hk y (D.sub k hk.le a hy)] at hz'
      exact ⟨y, ⟨hy, ⟨_, hz', (hI _ hk).left _ (D.mapsV k hk (D.sub k hk.le a hy))⟩⟩, rfl⟩
    · rintro ⟨y, ⟨hy, x, hx, e⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, ?_⟩
      show f k (Φ k y) ∈ K
      rw [hf k hk y (D.sub k hk.le a hy), ← e, (hI _ hk).right x (hKu hx)]; exact hx
  · refine le_trans (encard_le_encard_of_injOn (f := Ψ k) (t := {z | z ∈ U k a ∧ g k z = Ψ (k + 1) w}) ?_ ?_) (D.deg k hk a _)
    · rintro _ ⟨⟨y, hy, rfl⟩, e⟩
      rw [hf k hk y (D.sub k hk.le a hy)] at e
      refine ⟨by rw [(hI k hk.le).left y (D.sub k hk.le a hy)]; exact hy, ?_⟩
      rw [(hI k hk.le).left y (D.sub k hk.le a hy), ← e, (hI _ hk).left _ (D.mapsV k hk (D.sub k hk.le a hy))]
    · rintro _ ⟨⟨y, hy, rfl⟩, -⟩ _ ⟨⟨y', hy', rfl⟩, -⟩ e
      rw [(hI k hk.le).left y (D.sub k hk.le a hy), (hI k hk.le).left y' (D.sub k hk.le a hy')] at e
      rw [e]
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
    exact disjoint_left.1 (D.disj a b hab) hy ((hI m le_rfl).injOn (D.sub m le_rfl b hy') (D.sub m le_rfl a hy) e ▸ hy')

/-- **Both laws in one step.** -/
theorem exists_tests_domains : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ι : Type) [Fintype ι] (m : ℕ) (V : ℕ → Set ℂ) (φ g : ℕ → ℂ → ℂ) (U : ℕ → ι → Set ℂ) (d : ℕ → ι → ℕ), Discs m V φ g U d → ∀ (Λ : ℕ → ι → Set ℂ) (v : ℂ → ℝ) (β : ι → ℂ → ℝ) (B : ℕ),
    (∀ k ≤ m, ∀ a, Λ k a ⊆ U k a) → (∀ k < m, ∀ a, MapsTo (g k) (Λ k a) (Λ (k + 1) a)) → (∀ a, IsPreconnected (Λ 0 a)) → (∀ a, (Λ 0 a).Nonempty) → TestIn (V m) v → (∀ a, TestIn (U m a) (β a)) →
    (∀ a, ∀ z ∈ Λ m a, v z = 1) → (∀ a, ∀ z ∈ Λ m a, β a z = 1) → (∀ a, ∀ k ≤ m, ∏ j ∈ Finset.range k, d j a ≤ B) →
    ∃ h : ι → ℂ → ℝ, (∀ a, TestIn (V 0) (h a) ∧ ∀ z ∈ Λ 0 a, h a z = 1) ∧ ∑ a, energy (h a) ≤ C * (Fintype.card ι + B * ((energy v + ∑ a, energy (β a)) * (energy v + m)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, H⟩ := exists_tests
  refine ⟨C * 8, ENNReal.mul_ne_top hC (by norm_num), fun ι _ m V φ g U d D Λ v β B hΛ hΛm hΛc hΛn hv hβ hv1 hβ1 hB => ?_⟩
  obtain ⟨Φ, Ψ, f, hI, hf, T⟩ := D.exists_tower
  have hβV : ∀ a, TestIn (V m) (β a) := fun a => ⟨(hβ a).smooth, (hβ a).compact, (hβ a).sub.trans (D.sub m le_rfl a), (hβ a).nonneg, (hβ a).le_one⟩
  have hIm := hI m le_rfl
  have hval : ∀ (u : ℂ → ℝ), ∀ z ∈ V m, pull upper (Ψ m) u (Φ m z) = u z := fun u z hz => by rw [pull_of_mem (hIm.maps hz), hIm.left z hz]
  obtain ⟨h, h1, h2⟩ := H ι m f 57 (fun k a => Φ k '' U k a) d T (fun k a => Φ k '' Λ k a) (pull upper (Ψ m) v) (fun a => pull upper (Ψ m) (β a)) B (fun k hk a => image_mono (hΛ k hk a))
    (fun k hk a => by rintro _ ⟨y, hy, rfl⟩; exact ⟨g k y, hΛm k hk a hy, (hf k hk y (D.sub k hk.le a (hΛ k hk.le a hy))).symm⟩)
    (fun a => (hΛc a).image _ ((hI 0 (Nat.zero_le _)).holo.continuousOn.mono ((hΛ 0 (Nat.zero_le _) a).trans (D.sub 0 (Nat.zero_le _) a)))) (fun a => (hΛn a).image _)
    (testIn_upper.1 (hIm.symm.test hv).1) (fun a => testIn_upper.1 (hIm.symm.test (hβV a)).1)
    (fun a z hz => by
      have h3 := tsupport_pull_subset (hIm.symm.isCompact_preimage (hβV a).compact.isCompact (hβV a).sub) hz
      exact ⟨Ψ m z, (hβ a).sub h3.2, hIm.right z h3.1⟩)
    (by rintro a _ ⟨y, hy, rfl⟩; rw [hval v y (D.sub m le_rfl a (hΛ m le_rfl a hy)), hv1 a y hy])
    (by rintro a _ ⟨y, hy, rfl⟩; rw [hval (β a) y (D.sub m le_rfl a (hΛ m le_rfl a hy)), hβ1 a y hy]) hB
  have hI0 := hI 0 (Nat.zero_le _)
  refine ⟨fun a => pull (V 0) (Φ 0) (h a), fun a => ⟨(hI0.test (testIn_upper.2 (h1 a).1)).1, fun z hz => ?_⟩, ?_⟩
  · show pull (V 0) (Φ 0) (h a) z = 1
    rw [pull_of_mem (D.sub 0 (Nat.zero_le _) a (hΛ 0 (Nat.zero_le _) a hz))]; exact (h1 a).2 _ ⟨z, hz, rfl⟩
  refine (Finset.sum_le_sum fun a _ => (hI0.test (testIn_upper.2 (h1 a).1)).2).trans (h2.trans ?_)
  rw [hIm.energy_eq hv, Finset.sum_congr rfl fun a _ => hIm.energy_eq (hβV a), mul_assoc C]
  set S := energy v + ∑ a, energy (β a)
  gcongr
  have h3 : (S * (energy v + m * 57)) ^ (1 / 2 : ℝ) ≤ 8 * (S * (energy v + m)) ^ (1 / 2 : ℝ) := by
    calc (S * (energy v + m * 57)) ^ (1 / 2 : ℝ) ≤ (64 * (S * (energy v + m))) ^ (1 / 2 : ℝ) := by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          calc S * (energy v + m * 57) ≤ S * (64 * energy v + m * 64) := by gcongr; exacts [le_mul_of_one_le_left zero_le (by norm_num), by norm_num]
            _ = 64 * (S * (energy v + m)) := by ring
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show (64 : ℝ≥0∞) = 8 ^ (2 : ℝ) by rw [ENNReal.rpow_two]; norm_num, ← ENNReal.rpow_mul]; norm_num
  calc (Fintype.card ι : ℝ≥0∞) + B * (S * (energy v + m * 57)) ^ (1 / 2 : ℝ) ≤ 8 * Fintype.card ι + B * (8 * (S * (energy v + m)) ^ (1 / 2 : ℝ)) := add_le_add (le_mul_of_one_le_left zero_le (by norm_num)) (by gcongr)
    _ = _ := by ring

end MLC.Covering
