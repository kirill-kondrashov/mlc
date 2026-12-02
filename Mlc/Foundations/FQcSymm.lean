import Mlc.Foundations.FQcCurve
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Circular symmetrization and the condenser capacity: pieces of the Grötzsch extremal problem

**Circular symmetrization** (Pólya–Szegő; Hayman, *Multivalent functions*, ch. 4; Dubinin): for
`E ⊆ ℂ` and `ρ > 0`, `E* ∩ {|z| = ρ}` is empty if `E` misses the circle `{|z| = ρ}`, and otherwise
the closed arc `{ρ e^{iθ} : |θ| ≤ ℓ/(2ρ)}` centred on the positive axis, `ℓ = H¹(E ∩ {|z| = ρ})` the
length of `E` on the circle (the point `ρ` when `ℓ = 0`); `0 ∈ E*` iff `0 ∈ E` (`circSymm`).

**Condenser capacity** (Ahlfors, *Conformal invariants*, ch. 4; Lehto–Virtanen, ch. I, §6):
`cap(E, D) = inf ∫ |∇u|²` over the locally Lipschitz `u : ℂ → ℝ` with `u = 1` on `E` and `u = 0`
off `D` (`condenserCap`; `|∇u| = ‖Du‖` exists almost everywhere by Rademacher's theorem), and the
condenser modulus `2π / cap(E, D)` (`condenserMod`), which is `mod(D ∖ E)` for a ring (not proved
here).

Proved (register entry R208, pieces (i) and (iii)):

* **`Icc_subset_circSymm`** (piece (i)): if `E` is connected, contains `0` and meets `{|z| = r}`, it
  meets every circle `{|z| = ρ}`, `0 < ρ ≤ r` (`circle_meets_of_isPreconnected`), and its circular
  symmetrization contains the segment `[0, r]`;
* **`condenserCap_mono`**, **`condenserMod_anti`** (piece (iii)): `E ⊆ E'` gives
  `cap(E, D) ≤ cap(E', D)` and `mod(D ∖ E') ≤ mod(D ∖ E)`; hence `E* ⊇ [0, r]` gives
  `mod(𝔻 ∖ E*) ≤ mod(𝔻 ∖ [0, r])` (`condenserMod_circSymm_le`);
* `admissible_nonempty`: non-vacuity for compact sets in a disc.

Piece (ii) (the symmetrization of functions and its Lipschitz regularity) and the Pólya–Szegő
inequality are not formalized, so the extremality of the slit disc stays open here.
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Real

noncomputable section

/-- The circular symmetrization of a set `E ⊆ ℂ` with respect to the positive real axis. -/
def circSymm (E : Set ℂ) : Set ℂ :=
  {z | (z = 0 ∧ (0 : ℂ) ∈ E) ∨ (z ≠ 0 ∧ (E ∩ sphere 0 ‖z‖).Nonempty ∧
    ENNReal.ofReal (2 * ‖z‖ * |Complex.arg z|) ≤ μH[1] (E ∩ sphere 0 ‖z‖))}

/-- A connected set that contains `0` and meets `{|z| = r}` meets every circle `{|z| = ρ}`,
`0 ≤ ρ ≤ r`. -/
theorem circle_meets_of_isPreconnected {E : Set ℂ} (hE : IsPreconnected E) (h0 : (0 : ℂ) ∈ E)
    {r : ℝ} (hr : ∃ w ∈ E, ‖w‖ = r) {ρ : ℝ} (hρ : ρ ∈ Icc 0 r) : (E ∩ sphere 0 ρ).Nonempty := by
  obtain ⟨w, hw, hwr⟩ := hr
  have hconn : IsPreconnected ((fun z : ℂ => ‖z‖) '' E) := hE.image _ continuous_norm.continuousOn
  have := hconn.Icc_subset (mem_image_of_mem (fun z : ℂ => ‖z‖) h0)
    (mem_image_of_mem (fun z : ℂ => ‖z‖) hw)
  rw [show (fun z : ℂ => ‖z‖) 0 = 0 from norm_zero, show (fun z : ℂ => ‖z‖) w = r from hwr]
    at this
  obtain ⟨z, hz, hzρ⟩ := this hρ
  exact ⟨z, hz, mem_sphere_zero_iff_norm.2 hzρ⟩

/-- **Piece (i) of R208**: the circular symmetrization of a connected set that contains `0` and
meets `{|z| = r}` contains the segment `[0, r]`. -/
theorem Icc_subset_circSymm {E : Set ℂ} (hE : IsPreconnected E) (h0 : (0 : ℂ) ∈ E) {r : ℝ}
    (hr : ∃ w ∈ E, ‖w‖ = r) : (fun x : ℝ => (x : ℂ)) '' Icc 0 r ⊆ circSymm E := by
  rintro _ ⟨x, hx, rfl⟩
  rcases hx.1.eq_or_lt with h | h
  · left
    exact ⟨by rw [← h]; simp, h0⟩
  · right
    have hn : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
    refine ⟨by simp only []; exact_mod_cast h.ne', ?_, ?_⟩
    · rw [hn]; exact circle_meets_of_isPreconnected hE h0 hr hx
    · rw [Complex.arg_ofReal_of_nonneg h.le, abs_zero, mul_zero, ENNReal.ofReal_zero]
      exact zero_le _

/-! ### The condenser capacity -/

/-- The admissible functions of the condenser `(E, D)`: locally Lipschitz, `1` on `E`, `0` off
`D`. -/
def CondenserAdmissible (E D : Set ℂ) (u : ℂ → ℝ) : Prop :=
  LocallyLipschitz u ∧ (∀ z ∈ E, u z = 1) ∧ ∀ z, z ∉ D → u z = 0

/-- The capacity `inf ∫ |∇u|²` of the condenser `(E, D)`. -/
def condenserCap (E D : Set ℂ) : ℝ≥0∞ :=
  ⨅ (u : ℂ → ℝ) (_ : CondenserAdmissible E D u), ∫⁻ z, ENNReal.ofReal ‖fderiv ℝ u z‖ ^ 2

/-- The condenser modulus `2π / cap(E, D)`. -/
def condenserMod (E D : Set ℂ) : ℝ≥0∞ := ENNReal.ofReal (2 * π) / condenserCap E D

/-- **Monotonicity of the capacity**: a larger plate has a larger capacity. -/
theorem condenserCap_mono {E E' D : Set ℂ} (h : E ⊆ E') : condenserCap E D ≤ condenserCap E' D :=
  le_iInf₂ fun u hu => iInf₂_le u ⟨hu.1, fun z hz => hu.2.1 z (h hz), hu.2.2⟩

/-- **Piece (iii) of R208**: a larger plate has a smaller condenser modulus. -/
theorem condenserMod_anti {E E' D : Set ℂ} (h : E ⊆ E') : condenserMod E' D ≤ condenserMod E D :=
  ENNReal.div_le_div_left (condenserCap_mono h) _

/-- Consequence of pieces (i) and (iii): for a connected `E ∋ 0` meeting `{|z| = r}`,
`mod(𝔻 ∖ E*) ≤ mod(𝔻 ∖ [0, r])` for the condenser modulus. -/
theorem condenserMod_circSymm_le {E : Set ℂ} (hE : IsPreconnected E) (h0 : (0 : ℂ) ∈ E) {r : ℝ}
    (hr : ∃ w ∈ E, ‖w‖ = r) (D : Set ℂ) :
    condenserMod (circSymm E) D ≤ condenserMod ((fun x : ℝ => (x : ℂ)) '' Icc 0 r) D :=
  condenserMod_anti (Icc_subset_circSymm hE h0 hr)

/-- **Non-vacuity**: for `E` in the closed disc of radius `r < 1`, the function
`min 1 (max 0 ((1 - |z|)/(1 - r)))` is admissible for the condenser `(E, 𝔻)`. -/
theorem admissible_nonempty {E : Set ℂ} {r : ℝ} (hr : r < 1) (hE : E ⊆ closedBall 0 r) :
    CondenserAdmissible E (ball 0 1) fun z => min 1 (max 0 ((1 - ‖z‖) / (1 - r))) := by
  have hd : 0 < 1 - r := sub_pos.2 hr
  have hlip : LipschitzWith (Real.toNNReal (1 / (1 - r))) fun z : ℂ => (1 - ‖z‖) / (1 - r) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, ← sub_div, abs_div,
      abs_of_pos hd, div_le_iff₀ hd]
    have := abs_norm_sub_norm_le a b
    rw [← dist_eq_norm] at this
    calc |1 - ‖a‖ - (1 - ‖b‖)| = |‖a‖ - ‖b‖| := by rw [abs_sub_comm]; ring_nf
      _ ≤ dist a b := this
      _ = 1 / (1 - r) * dist a b * (1 - r) := by field_simp
  refine ⟨(hlip.locallyLipschitz.const_max 0).const_min 1, fun z hz => ?_, fun z hz => ?_⟩
  · have hz' : ‖z‖ ≤ r := by simpa using hE hz
    have : 1 ≤ (1 - ‖z‖) / (1 - r) := by rw [le_div_iff₀ hd]; linarith
    simp [le_max_of_le_right this]
  · have hz' : 1 ≤ ‖z‖ := by simpa using hz
    have : (1 - ‖z‖) / (1 - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    simp [max_eq_left this]

end

end MLC.Foundations.Qc
