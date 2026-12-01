import Mlc.Research.NestModulus
import Mlc.Research.Wave.WG2Closure
import Mlc.Research.Wave.WG2Postcritical
/-!
# The semicontinuity of the degeneration from the semicontinuity of a set (node H4 of G.3.2.2)

The degeneration of a level is `W = 1 / m(A)` where `m(A)` is the modulus of the annulus between a
compact full set `A` and the range domain `V`, and `A` is the hull that the level measures (the
filled Julia set for the quadratic-like degeneration, a hull of the postcritical set or a
pseudo-Siegel disk for the pseudo-Siegel degeneration). This module proves the logical decomposition
of hypothesis (S) of `WG2Closure.lean`:

* `extWidth_loopFamily_antitone`: with the modulus taken as the extremal width of the separating
  loops of the repository, a larger inner set has the smaller modulus (the set `A` enters through
  `loopFamily_mono`).
* `fillSet_mono`, `hullModulus_antitone`: the full hull is monotone, so the modulus of the
  complement of the full hull is antitone in the set itself; no semicontinuity of the hull (which
  fails: a circle minus a small arc) is needed, only that of the set before filling.
* `eventually_modulus_lt`: if the set is lower semicontinuous (the limit set lies in every
  small thickening of the nearby sets) and the modulus is uniformly continuous under thickening
  (the nearby sets lose at most `η` of modulus under a small thickening), then the modulus is upper
  semicontinuous.
* `eventually_width_gt`: the reciprocal of a positive upper semicontinuous modulus is
  lower semicontinuous, which is the direction that the closure needs.
* `lscWidths_of_setLsc_thickening`: for a prefix system whose widths are the reciprocal moduli of
  sets `A k y`, the two analytic inputs (lower semicontinuity of the sets on the prefix classes and
  the thickening continuity of the modulus) give the hypothesis (S).
* `postcritical_width_lsc`: for the width measured against the postcritical set of the quadratic
  family (compact postcritical set), the first input is proved (`WG2Postcritical.lean`), and (S)
  holds modulo the thickening continuity of the modulus.

The thickening continuity of the modulus is the open leaf G.3.2.2.2.3.2 of the problem tree; it is
a classical estimate of conformal geometry that is not formalized.
-/

namespace MLC.Research.WG2

open Set Filter Topology MeasureTheory

noncomputable section

/-- **A larger inner set has the smaller modulus.** For `K' ⊆ K`, the extremal width of the loops of
`O ∖ K` that separate `K` from the complement of `O` is at most that of the loops of `O ∖ K'` that
separate `K'`. -/
theorem extWidth_loopFamily_antitone {K K' O : Set ℂ} (hK : K' ⊆ K) :
    extWidth volume (loopFamily (O \ K) K O) ≤ extWidth volume (loopFamily (O \ K') K' O) :=
  extWidth_mono (loopFamily_mono (fun _ hz => ⟨hz.1, fun h => hz.2 (hK h)⟩) hK subset_rfl)

/-- The full hull of a set `A` of the plane: the points that cannot be joined to infinity by a
connected set in the complement of `A` (for a compact `A`, the complement of the unbounded
component of `Aᶜ`). -/
def fillSet (A : Set ℂ) : Set ℂ :=
  {z | ¬ ∃ S : Set ℂ, IsPreconnected S ∧ z ∈ S ∧ S ⊆ Aᶜ ∧ ¬ Bornology.IsBounded S}

theorem subset_fillSet (A : Set ℂ) : A ⊆ fillSet A :=
  fun _ hz ⟨_, _, hzS, hSA, _⟩ => hSA hzS hz

/-- **The full hull is monotone.** (The hull is not lower semicontinuous in general: a circle minus
a small arc has the arc as its full hull, while the circle has the disc.) -/
theorem fillSet_mono {A C : Set ℂ} (h : A ⊆ C) : fillSet A ⊆ fillSet C :=
  fun _ hz ⟨S, hS, hzS, hSC, hSu⟩ => hz ⟨S, hS, hzS, fun _ hx hxA => hSC hx (h hxA), hSu⟩

/-- The modulus (extremal width of the separating loops, an extended nonnegative real) of the annulus
between the full hull of `B` and the complement of `O`. -/
def hullModulus (O B : Set ℂ) : ENNReal :=
  extWidth volume (loopFamily (O \ fillSet B) (fillSet B) O)

/-- **The modulus of the complement of the full hull is antitone in the set itself**: a larger set
has the smaller modulus, so only the semicontinuity of the set before filling is needed. -/
theorem hullModulus_antitone {O B C : Set ℂ} (h : B ⊆ C) : hullModulus O C ≤ hullModulus O B :=
  extWidth_loopFamily_antitone (fillSet_mono h)

/-- **Lower semicontinuity of a set and thickening continuity of the modulus give the upper
semicontinuity of the modulus.** Here `m` is any modulus functional on sets that decreases when the
set grows, along a filter `F` (for instance the neighbourhood filter within a prefix class). -/
theorem eventually_modulus_lt {X : Type*} {F : Filter X} (A : X → Set ℂ) (A₀ : Set ℂ)
    (m : Set ℂ → ℝ) (hmono : ∀ B C, B ⊆ C → m C ≤ m B)
    (hset : ∀ ε > 0, ∀ᶠ y in F, A₀ ⊆ Metric.thickening ε (A y))
    (hthick : ∀ η > 0, ∃ ε > 0, ∀ᶠ y in F, m (A y) ≤ m (Metric.thickening ε (A y)) + η)
    {b : ℝ} (hb : m A₀ < b) : ∀ᶠ y in F, m (A y) < b := by
  obtain ⟨ε, hε, hev⟩ := hthick ((b - m A₀) / 2) (by linarith)
  filter_upwards [hset ε hε, hev] with y h1 h2
  have h3 : m (Metric.thickening ε (A y)) ≤ m A₀ := hmono _ _ h1
  linarith

/-- **The reciprocal of an upper semicontinuous positive modulus is lower semicontinuous**: the
degeneration `W = 1 / m` has at most the liminf of the nearby degenerations. -/
theorem eventually_width_gt {X : Type*} {F : Filter X} (A : X → Set ℂ) (A₀ : Set ℂ)
    (m : Set ℂ → ℝ) (hpos : ∀ B, 0 < m B) (hmono : ∀ B C, B ⊆ C → m C ≤ m B)
    (hset : ∀ ε > 0, ∀ᶠ y in F, A₀ ⊆ Metric.thickening ε (A y))
    (hthick : ∀ η > 0, ∃ ε > 0, ∀ᶠ y in F, m (A y) ≤ m (Metric.thickening ε (A y)) + η)
    {a : ℝ} (ha : a < (m A₀)⁻¹) : ∀ᶠ y in F, a < (m (A y))⁻¹ := by
  by_cases ha0 : a ≤ 0
  · exact Eventually.of_forall fun y => lt_of_le_of_lt ha0 (inv_pos.2 (hpos _))
  · push_neg at ha0
    have h1 : m A₀ < a⁻¹ := by
      have := (lt_inv_comm₀ ha0 (hpos A₀)).1 ha
      exact this
    filter_upwards [eventually_modulus_lt A A₀ m hmono hset hthick h1] with y hy
    exact (lt_inv_comm₀ ha0 (hpos _)).2 hy

/-- **The hypothesis (S) from the two analytic inputs.** Let the width of the level `k` of `y` be the
reciprocal modulus of the set `A k y` for a positive modulus functional `m` that decreases when the
set grows. If, on every prefix class, the sets are lower semicontinuous and the modulus is uniformly
continuous under thickening, then the widths are lower semicontinuous on the prefix classes. -/
theorem lscWidths_of_setLsc_thickening {X : Type*} [TopologicalSpace X] (S : PrefixSystem X)
    (A : ℕ → X → Set ℂ) (m : Set ℂ → ℝ) (hpos : ∀ B, 0 < m B)
    (hmono : ∀ B C, B ⊆ C → m C ≤ m B) (hw : ∀ k y, (S.tow y).width k = (m (A k y))⁻¹)
    (hset : ∀ x k y, y ∈ S.cls k x → ∀ ε > 0,
      ∀ᶠ y' in 𝓝[S.cls k x] y, A k y ⊆ Metric.thickening ε (A k y'))
    (hthick : ∀ x k y, y ∈ S.cls k x → ∀ η > 0, ∃ ε > 0,
      ∀ᶠ y' in 𝓝[S.cls k x] y, m (A k y') ≤ m (Metric.thickening ε (A k y')) + η) :
    S.LscWidths := fun x k y hy a ha => by
  have ha' : a < (S.tow y).width k := ha
  rw [hw k y] at ha'
  have hev := eventually_width_gt (F := 𝓝[S.cls k x] y) (A k) (A k y) m hpos hmono
    (hset x k y hy) (hthick x k y hy) ha'
  show ∀ᶠ y' in 𝓝[S.cls k x] y, a < (S.tow y').width k
  filter_upwards [hev] with y' hy'
  rw [hw k y']
  exact hy'

/-- **Option 1 of node (a): the width against the postcritical set of the quadratic family is lower
semicontinuous in the parameter**, given the thickening continuity of the modulus. For `c₀` with
compact postcritical set (for instance `c₀ ∈ M`) and a positive antitone modulus functional `m`, the
reciprocal modulus at `c₀` is at most the liminf of the reciprocal moduli at the nearby parameters. -/
theorem postcritical_width_lsc {c₀ : ℂ} (hK : IsCompact (postcritical c₀)) (m : Set ℂ → ℝ)
    (hpos : ∀ B, 0 < m B) (hmono : ∀ B C, B ⊆ C → m C ≤ m B)
    (hthick : ∀ η > 0, ∃ ε > 0, ∀ᶠ c in 𝓝 c₀,
      m (postcritical c) ≤ m (Metric.thickening ε (postcritical c)) + η)
    {a : ℝ} (ha : a < (m (postcritical c₀))⁻¹) : ∀ᶠ c in 𝓝 c₀, a < (m (postcritical c))⁻¹ :=
  eventually_width_gt (F := 𝓝 c₀) postcritical (postcritical c₀) m hpos hmono
    (fun _ hε => postcritical_subset_thickening hK hε) hthick ha

end

end MLC.Research.WG2
