import MlcUnconditional.Compactness
import MlcUnconditional.Necklace
import MlcUnconditional.RayCore

/-!
# The links to the external proof, one by one

The necklace statement without hypotheses uses two estimates of the size of the copies from the external project (Jaswal, Kurik). Here each of them is a hypothesis, as weak as we can make it, and the two are kept apart.

* `Room κ l n`: the copy `K_{n+1}` is not large compared with the area *between the copies*, `κ diam(K_{n+1})² ≤ area(K_n ∖ K_{n+1}) + area(K_{n+1} ∖ K_{n+2})`. The estimate `Fat` compares with the area of the two main components only,
  so it is stronger (`Fat.room`).
* `Core B W l`: the nest is not covered by our own theorems: from some level on the periods are less than `B n`, and there are no long bounded windows.
* **`PrimitiveLink`**: every core nest with infinitely many primitive levels has room with constants `κ n` of divergent sum. **`SatelliteLink`**: the same for the core nests of satellite copies with unbounded periods. The constants depend on the nest,
  they can tend to `0`, and at most levels they can be `0`.
* **`statement_of_links`**: the two links imply the necklace statement, and nothing else is used from the size estimates. `satellite_shrinks_of_link`: for the satellite nests the second link is enough.
* **`CoreLink`**, `statement_of_coreLink`: both links as one statement, all that is left. `primitiveLink_of_amplification`: the first link from one inequality on planar pairs.
* `primitiveLink`, `satelliteLink`: both links hold, by the external project. The first one uses only the estimate for primitive copies, the second one only the estimate for satellite copies at records.

So a proof of one of the two hypotheses by other means breaks one link, and the other one stays. This is the list of what is left. The one-sided inequality in `BrokenRays.lean` is an example of a link that is broken: it uses nothing of the
external project.
-/

open Set Filter Topology Metric MeasureTheory

namespace MLC.Necklace

noncomputable section

/-- **Room between the copies.** -/
def Room (κ : ℝ) (l : ℕ → T.P) (n : ℕ) : Prop :=
  ENNReal.ofReal (κ * diam (T.copy (T.pre l (n + 1))) ^ 2) ≤ volume (Subtype.val '' T.copy (T.pre l n) \ Subtype.val '' T.copy (T.pre l (n + 1))) +
    volume (Subtype.val '' T.copy (T.pre l (n + 1)) \ Subtype.val '' T.copy (T.pre l (n + 1 + 1)))

/-- The main component of a copy is in the copy, and not in the next one. -/
lemma main_subset_ring (l : ℕ → T.P) (n : ℕ) : T.main (T.pre l n) ⊆ Subtype.val '' T.copy (T.pre l n) \ Subtype.val '' T.copy (T.pre l (n + 1)) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨⟨_, ⟨x, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨_, ⟨y, rfl⟩, e⟩
  have h1 := Subtype.val_injective e
  rw [pre_succ, T.comp_append] at h1
  have h2 := T.comp_injective _ h1
  refine tuning.card_disj (l n) y ?_
  change ((T.comp [l n] y : M) : ℂ) ∈ Card
  rw [h2]; exact hx

/-- The estimate of the external project is stronger. -/
theorem Fat.room {κ : ℝ} {l : ℕ → T.P} {n : ℕ} (h : Fat κ l n) : Room κ l n :=
  h.trans (add_le_add (measure_mono (main_subset_ring l n)) (measure_mono (main_subset_ring l (n + 1))))

/-- **A nest with room of divergent sum shrinks.** The parts between the copies are disjoint. -/
theorem shrinks_of_room {κ : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) (hdiv : ¬ Summable κ) {l : ℕ → T.P} (h : ∀ n, Room (κ n) l n) : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  have hanti : Antitone fun n => Subtype.val '' T.copy (T.pre l n) := fun m n hmn => image_mono (antitone_copy l hmn)
  have hmeas : ∀ n, MeasurableSet (Subtype.val '' T.copy (T.pre l n) : Set ℂ) := fun n => ((isCompact_copy _).image continuous_subtype_val).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint fun n => Subtype.val '' T.copy (T.pre l n) \ Subtype.val '' T.copy (T.pre l (n + 1))) := by
    have key : ∀ m n, m < n → Disjoint (Subtype.val '' T.copy (T.pre l m) \ Subtype.val '' T.copy (T.pre l (m + 1))) (Subtype.val '' T.copy (T.pre l n) \ Subtype.val '' T.copy (T.pre l (n + 1))) :=
      fun m n hmn => disjoint_left.2 fun z hz hz' => hz.2 (hanti hmn hz'.1)
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact key m n h
    · exact (key n m h).symm
  have hv : ∑' n, volume (Subtype.val '' T.copy (T.pre l n) \ Subtype.val '' T.copy (T.pre l (n + 1))) ≠ ⊤ := by
    rw [← measure_iUnion hdisj fun n => MeasurableSet.diff (hmeas n) (hmeas _)]
    refine ((measure_mono (iUnion_subset fun n => ?_)).trans_lt isCompact_M.isBounded.measure_lt_top).ne
    rintro _ ⟨⟨x, -, rfl⟩, -⟩; exact x.2
  exact tendsto_zero_of_divergent (fun m n hmn => diam_mono (antitone_copy l hmn) (isCompact_copy _).isBounded) (fun n => diam_nonneg) hv hκ hdiv h

/-! ## The core -/

/-- **The core**: from some level on the periods are less than `B n`, and for some `k` there is no window of `W (the levels before) b k` satellite levels of periods `≤ b`. -/
def Core (B : ℕ → ℕ) (W : List T.P → ℕ → ℕ → ℕ) (l : ℕ → T.P) : Prop :=
  (∃ N, ∀ n, N ≤ n → T.period (l n) < B n) ∧ ∃ k, ∀ m b, ∃ j < W (T.pre l m) b k, l (m + j) ∉ Sat b

/-- **Outside the core every nest shrinks**, for suitable functions `B` and `W`. -/
theorem exists_core : ∃ (B : ℕ → ℕ) (W : List T.P → ℕ → ℕ → ℕ), ∀ l : ℕ → T.P, ¬ Core B W l → Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := shrinks_of_level_bound
  obtain ⟨W, hW⟩ := shrinks_of_windows
  refine ⟨B, W, fun l h => ?_⟩
  rw [Core, not_and_or] at h
  rcases h with h | h
  · push Not at h; exact hB l h
  · push Not at h; exact hW l h

/-- The bound for the periods in the core. -/
def coreB : ℕ → ℕ := exists_core.choose
/-- The length of the windows in the core. -/
def coreW : List T.P → ℕ → ℕ → ℕ := exists_core.choose_spec.choose

lemma shrinks_of_not_core {l : ℕ → T.P} (h : ¬ Core coreB coreW l) : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := exists_core.choose_spec.choose_spec l h

/-- **A nest shrinks if its tail does.** The tuning map is uniformly continuous. -/
theorem shrinks_of_shift {l : ℕ → T.P} (r : ℕ) (h : Tendsto (fun n => diam (T.copy (T.pre (fun k => l (r + k)) n))) atTop (𝓝 0)) : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  refine shrinks_of_unique fun c c' hc hc' => ?_
  obtain ⟨d, rfl, hd⟩ := Wr.shift r hc
  obtain ⟨d', rfl, hd'⟩ := Wr.shift r hc'
  have h1 := (Research.Nest.tendsto_diam_zero_iff (fun n => isCompact_copy _) (antitone_copy _)).1 h
  rw [h1 (mem_iInter.2 hd') (mem_iInter.2 hd)]

/-! ## The two links -/

/-- **The link for the primitive levels.** -/
def PrimitiveLink : Prop := ∀ l : ℕ → T.P, Core coreB coreW l → (∃ᶠ n in atTop, ¬ T.satellite (l n)) → ∃ κ : ℕ → ℝ, (∀ n, 0 ≤ κ n) ∧ ¬ Summable κ ∧ ∀ n, Room (κ n) l n

/-- **The link for the satellite nests.** -/
def SatelliteLink : Prop := ∀ l : ℕ → T.P, Core coreB coreW l → (∀ n, T.satellite (l n)) → (∀ b, ∃ n, b < T.period (l n)) → ∃ κ : ℕ → ℝ, (∀ n, 0 ≤ κ n) ∧ ¬ Summable κ ∧ ∀ n, Room (κ n) l n

/-- **The satellite nests need only the second link.** -/
theorem satellite_shrinks_of_link (hS : SatelliteLink) (l : ℕ → T.P) (hl : ∀ n, T.satellite (l n)) : Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) := by
  by_cases hc : Core coreB coreW l
  swap
  · exact shrinks_of_not_core hc
  by_cases hb : ∀ b, ∃ n, b < T.period (l n)
  · obtain ⟨κ, h1, h2, h3⟩ := hS l hc hl hb
    exact shrinks_of_room h1 h2 h3
  · push Not at hb
    obtain ⟨b, hb⟩ := hb
    exact shrinks_of_bounded_satellite (r := 0) (b := b) fun n _ => ⟨hl n, hb n⟩

/-- **The two links imply the necklace statement.** -/
theorem statement_of_links (hP : PrimitiveLink) (hS : SatelliteLink) : Statement := fun l => by
  by_cases hp : ∃ᶠ n in atTop, ¬ T.satellite (l n)
  · by_cases hc : Core coreB coreW l
    · obtain ⟨κ, h1, h2, h3⟩ := hP l hc hp
      exact shrinks_of_room h1 h2 h3
    · exact shrinks_of_not_core hc
  · rw [not_frequently] at hp
    obtain ⟨r, hr⟩ := eventually_atTop.1 hp
    exact shrinks_of_shift r (satellite_shrinks_of_link hS _ fun n => not_not.1 (hr (r + n) (Nat.le_add_right _ _)))

/-- Constants that are `κ₀` at infinitely many levels, and `0` at the others. -/
lemma exists_constants {κ₀ : ℝ} (hκ : 0 < κ₀) {l : ℕ → T.P} {p : ℕ → Prop} (hp : ∃ᶠ n in atTop, p n) (h : ∀ n, p n → Room κ₀ l n) : ∃ κ : ℕ → ℝ, (∀ n, 0 ≤ κ n) ∧ ¬ Summable κ ∧ ∀ n, Room (κ n) l n := by
  classical
  refine ⟨fun n => if p n then κ₀ else 0, fun n => by dsimp only; split_ifs <;> [exact hκ.le; exact le_rfl], fun hs => ?_, fun n => ?_⟩
  · obtain ⟨n, h1, h2⟩ := (hp.and_eventually (hs.tendsto_atTop_zero.eventually (gt_mem_nhds hκ))).exists
    rw [ite_eq_left h1] at h2; exact lt_irrefl _ h2
  · by_cases hn : p n
    · simp only [ite_eq_left hn]; exact h n hn
    · simp only [ite_eq_right hn, Room, zero_mul, ENNReal.ofReal_zero]; exact zero_le

/-- Infinitely many levels have a period that is not smaller than all earlier ones, if the periods are unbounded. -/
lemma frequently_record {q : ℕ → ℕ} (hq : ∀ b, ∃ n, b < q n) (p₀ : ℕ) : ∃ᶠ n in atTop, 1 ≤ n ∧ p₀ ≤ q n ∧ ∀ k < n, q k ≤ q n := by
  classical
  refine frequently_atTop.2 fun N => ?_
  set b := max p₀ ((Finset.range (N + 1)).sup q) with hb
  have h1 := Nat.find_spec (hq b)
  have h2 : ∀ k < Nat.find (hq b), q k ≤ b := fun k hk => not_lt.1 (Nat.find_min (hq b) hk)
  have h3 : N < Nat.find (hq b) := by
    by_contra h
    have h4 : q (Nat.find (hq b)) ≤ (Finset.range (N + 1)).sup q := Finset.le_sup (f := q) (Finset.mem_range.2 (by omega))
    exact absurd (h4.trans (le_max_right _ _)) (not_le.2 h1)
  exact ⟨Nat.find (hq b), h3.le, by omega, (le_max_left _ _).trans h1.le, fun k hk => (h2 k hk).trans h1.le⟩

/-- **The first link holds, by the external estimate for the primitive copies.** -/
theorem primitiveLink : PrimitiveLink := fun l _ hl => by
  obtain ⟨κ, hκ, h⟩ := fat_primitive
  exact exists_constants hκ hl fun n hn => (h l n hn).room

/-- **The second link holds, by the external estimate for the satellite copies at records.** -/
theorem satelliteLink : SatelliteLink := fun l _ hl hb => by
  obtain ⟨κ, hκ, p₀, h⟩ := fat_record
  exact exists_constants hκ (frequently_record hb p₀) fun n hn => (h l hl n hn.1 hn.2.1 hn.2.2).room

/-! ## The one statement that is left -/

/-- **What is left, as one statement.** For every nest of the core, from some level on: `κ n · diam(K_{n+1})² ≤ area(K_n ∖ K_{n+2})`, with constants `κ n ≥ 0` whose sum diverges. The constants depend on the nest, can tend to `0`, and can be `0` at most levels. -/
def CoreLink : Prop := ∀ l : ℕ → T.P, Core coreB coreW l → ∃ (r : ℕ) (κ : ℕ → ℝ), (∀ n, 0 ≤ κ n) ∧ ¬ Summable κ ∧ ∀ n, Room (κ n) (fun k => l (r + k)) n

/-- **The one statement implies the necklace statement.** -/
theorem statement_of_coreLink (h : CoreLink) : Statement := fun l => by
  by_cases hc : Core coreB coreW l
  · obtain ⟨r, κ, h1, h2, h3⟩ := h l hc
    exact shrinks_of_shift r (shrinks_of_room h1 h2 h3)
  · exact shrinks_of_not_core hc

/-- The necklace statement is the necklace statement for the core. -/
theorem statement_iff_core : Statement ↔ ∀ l : ℕ → T.P, Core coreB coreW l → Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0) :=
  ⟨fun h l _ => h l, fun h l => by by_cases hc : Core coreB coreW l <;> [exact h l hc; exact shrinks_of_not_core hc]⟩

/-- In the core a nest that is satellite from some level on has unbounded periods from there on. -/
lemma Core.unbounded {B : ℕ → ℕ} {W : List T.P → ℕ → ℕ → ℕ} {l : ℕ → T.P} (hc : Core B W l) {r : ℕ} (hr : ∀ n, r ≤ n → T.satellite (l n)) (b : ℕ) : ∃ n, b < T.period (l (r + n)) := by
  by_contra! h
  obtain ⟨k, hk⟩ := hc.2
  obtain ⟨j, -, hj⟩ := hk r b
  exact hj ⟨hr _ (Nat.le_add_right _ _), h j⟩

/-- **The one statement holds, by the two external estimates.** -/
theorem coreLink : CoreLink := fun l hc => by
  by_cases hp : ∃ᶠ n in atTop, ¬ T.satellite (l n)
  · obtain ⟨κ, h⟩ := primitiveLink l hc hp
    exact ⟨0, κ, h.1, h.2.1, by simpa using h.2.2⟩
  · rw [not_frequently] at hp
    obtain ⟨r, hr⟩ := eventually_atTop.1 hp
    have hs : ∀ n, r ≤ n → T.satellite (l n) := fun n hn => not_not.1 (hr n hn)
    obtain ⟨κ, hκ, p₀, h⟩ := fat_record
    obtain ⟨κ', h'⟩ := exists_constants hκ (frequently_record (hc.unbounded hs) p₀) fun n hn => (h (fun k => l (r + k)) (fun k => hs _ (Nat.le_add_right _ _)) n hn.1 hn.2.1 hn.2.2).room
    exact ⟨r, κ', h'⟩

/-! ## The deepest statement behind the first link -/

/-- **The first link follows from linear amplification**, a statement on planar pairs in which the Mandelbrot set does not occur. -/
theorem primitiveLink_of_amplification (h31 : Height.Theorem31) : PrimitiveLink := fun l _ hl => by
  obtain ⟨κ, hκ, h⟩ := fat_primitive_of_amplification h31
  exact exists_constants hκ hl fun n hn => (h l n hn).room

/-- The necklace statement, by the two links. -/
theorem statement_by_links : Statement := statement_of_links primitiveLink satelliteLink

/-- **A test of the statement by rays**: `RayCoreLink` (`RayCore.lean`) is true, by the external proof. -/
theorem rayCoreLink : RayCoreLink := locallyConnectedSpace_iff_rayCoreLink.1 (Dictionary.M_eq ▸ mandelbrot_locallyConnected)

end

end MLC.Necklace
