import Mlc.Research.FastSatellite
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne

/-!
# Shrinking of satellite chains is a tail property

`FastSatellite.lean` shows that the words of windows whose nest of copies shrinks are residual.
The tuning of a window is a homeomorphism of `M` onto its copy (Douady–Hubbard), so here the
tunings of the family are injective (`hinj`, a hypothesis of the abstract monoid action). Then
whether a word shrinks does not depend on any finite beginning of it
(`shrinking_shift_iff`, `shrinking_drop_iff`), and two consequences follow.

* **All or densely not** (`shrinking_forall_or_dense_compl`): either every word over `S` shrinks,
  which is the shrinking of nests along `S` that Problem 4.3 asks for in the satellite case, or the
  words that do not shrink are dense. A counterexample to MLC along `S`, if there is one, sits
  behind every finite word.
* **Zero or one** (`shrinking_measure_zero_or_one`): for independent random windows (random
  rotation numbers, with any laws, which may depend on the level) the probability that the nest
  shrinks is `0` or `1`, by Kolmogorov's law. For laws of bounded support it is `1` by the
  published bounded-type theory (not formalized here); for laws with a heavy enough tail the words
  are fast and shrink. Neither theorem decides the value for a general law.

The set of shrinking words is also exactly the countable intersection of the open sets `Reaches k`
(`shrinking_eq_iInter_reaches`), a dense `G_δ` when the family has small copies.
-/

namespace MLC.Research

open Set Filter Topology Metric MeasureTheory ProbabilityTheory

noncomputable section

namespace FastChain

variable {W X : Type*} [Monoid W] [MulAction W X]

/-- A word is its first window followed by the shifted word. -/
theorem prefixProd_succ' (a : ℕ → W) (n : ℕ) :
    prefixProd a (n + 1) = a 0 * prefixProd (fun i => a (i + 1)) n := by
  induction n with
  | zero => simp [prefixProd]
  | succ n ih =>
    calc prefixProd a (n + 2) = prefixProd a (n + 1) * a (n + 1) := rfl
      _ = a 0 * prefixProd (fun i => a (i + 1)) n * a (n + 1) := by rw [ih]
      _ = a 0 * prefixProd (fun i => a (i + 1)) (n + 1) := mul_assoc _ _ _

variable [MetricSpace X] [CompactSpace X] [ContinuousConstSMul W X]
variable {S : Type*} (ι : S → W)

/-- The shrinking words are exactly those that reach every precision. -/
theorem shrinking_eq_iInter_reaches : Shrinking (S := S) ι X = ⋂ k, Reaches (S := S) ι X k := by
  refine Subset.antisymm (fun a ha => mem_iInter.2 fun k => ?_) (iInter_reaches_subset_shrinking ι)
  obtain ⟨n, hn⟩ := (ha.eventually_lt_const (Nat.one_div_pos_of_nat (n := k))).exists
  exact ⟨n, hn⟩

/-- **Shrinking forgets the first window**, when the tunings are injective. -/
theorem shrinking_shift_iff (hinj : ∀ s : S, Function.Injective fun x : X => ι s • x)
    (a : ℕ → S) :
    a ∈ Shrinking (S := S) ι X ↔ (fun i => a (i + 1)) ∈ Shrinking (S := S) ι X := by
  set K : ℕ → Set X := fun n => copyOf (X := X) (prefixProd (ι ∘ fun i => a (i + 1)) n) with hKdef
  set u : X → X := fun x => ι (a 0) • x with hu
  have himage : ∀ n, copyOf (X := X) (prefixProd (ι ∘ a) (n + 1)) = u '' K n := fun n => by
    rw [prefixProd_succ', copyOf_mul]
    rfl
  have hK : ∀ n, IsCompact (K n) := fun n => isCompact_copyOf _
  have hanti : Antitone K := copyOf_prefixProd_antitone _
  have hcont : Continuous u := continuous_const_smul _
  have key : (⋂ n, u '' K n).Subsingleton ↔ (⋂ n, K n).Subsingleton := by
    constructor
    · intro h x hx y hy
      refine hinj (a 0) (h (mem_iInter.2 fun n => ?_) (mem_iInter.2 fun n => ?_))
      · exact mem_image_of_mem u (mem_iInter.1 hx n)
      · exact mem_image_of_mem u (mem_iInter.1 hy n)
    · intro h y hy z hz
      have lift : ∀ w ∈ ⋂ n, u '' K n, ∃ x ∈ ⋂ n, K n, u x = w := by
        intro w hw
        obtain ⟨x, -, hxw⟩ := mem_iInter.1 hw 0
        refine ⟨x, mem_iInter.2 fun n => ?_, hxw⟩
        obtain ⟨x', hx', hx'w⟩ := mem_iInter.1 hw n
        rwa [← hinj (a 0) (hx'w.trans hxw.symm)]
      obtain ⟨x, hx, rfl⟩ := lift y hy
      obtain ⟨x', hx', rfl⟩ := lift z hz
      rw [h hx hx']
  have h1 := Nest.tendsto_diam_zero_iff (fun n => (hK n).image hcont)
    (fun _ _ hmn => image_mono (hanti hmn))
  have h2 := Nest.tendsto_diam_zero_iff hK hanti
  change Tendsto (fun n => diam (copyOf (X := X) (prefixProd (ι ∘ a) n))) atTop (𝓝 0) ↔
    Tendsto (fun n => diam (K n)) atTop (𝓝 0)
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [himage]
  rw [h1, h2, key]

/-- **Shrinking is a tail property:** it does not depend on the first `m` windows. -/
theorem shrinking_drop_iff (hinj : ∀ s : S, Function.Injective fun x : X => ι s • x)
    (m : ℕ) (a : ℕ → S) :
    a ∈ Shrinking (S := S) ι X ↔ (fun i => a (m + i)) ∈ Shrinking (S := S) ι X := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [shrinking_shift_iff ι hinj a, ih fun i => a (i + 1)]
    have : (fun i => a (m + i + 1)) = fun i => a (m + 1 + i) := by
      funext i
      congr 1
      omega
    rw [this]

/-- **All words shrink, or the words that do not shrink are dense.** -/
theorem shrinking_forall_or_dense_compl [TopologicalSpace S] [DiscreteTopology S]
    (hinj : ∀ s : S, Function.Injective fun x : X => ι s • x) :
    (∀ a : ℕ → S, a ∈ Shrinking (S := S) ι X) ∨ Dense (Shrinking (S := S) ι X)ᶜ := by
  by_cases h : ∀ a : ℕ → S, a ∈ Shrinking (S := S) ι X
  · exact Or.inl h
  right
  obtain ⟨b, hb⟩ := not_forall.1 h
  rw [dense_iff_inter_open]
  rintro U hU ⟨a, ha⟩
  obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.1 hU a ha
  set N := I.sup id + 1
  have hIN : ∀ i ∈ I, i < N := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  set c : ℕ → S := fun i => if i < N then a i else b (i - N) with hc
  refine ⟨c, hIU fun i hi => ?_, fun hcS => hb ?_⟩
  · have : c i = a i := if_pos (hIN i hi)
    rw [this]
    exact (hu i hi).2
  · have htail : (fun i => c (N + i)) = b := by
      funext i
      simp [hc]
    exact htail ▸ (shrinking_drop_iff ι hinj N c).1 hcS

/-! ### Independent random windows -/

section Random

variable [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

omit [CompactSpace X] [ContinuousConstSMul W X] in
theorem measurableSet_reaches (k : ℕ) : MeasurableSet (Reaches (S := S) ι X k) := by
  have : Reaches (S := S) ι X k =
      ⋃ n, (fun (a : ℕ → S) (i : Fin n) => a i) ⁻¹'
        ((fun (a : ℕ → S) (i : Fin n) => a i) '' {a | diam
          (copyOf (X := X) (prefixProd (ι ∘ a) n)) < 1 / ((k : ℝ) + 1)}) := by
    ext a
    simp only [Reaches, mem_setOf_eq, mem_iUnion, mem_preimage, mem_image]
    refine exists_congr fun n => ⟨fun h => ⟨a, h, rfl⟩, ?_⟩
    rintro ⟨b, hb, hba⟩
    rwa [prefixProd_congr (a := ι ∘ a) (b := ι ∘ b) fun i hi => by
      simp [(congrFun hba ⟨i, hi⟩).symm]]
  rw [this]
  exact MeasurableSet.iUnion fun n =>
    (to_countable _).measurableSet.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply _)

theorem measurableSet_shrinking : MeasurableSet (Shrinking (S := S) ι X) := by
  rw [shrinking_eq_iInter_reaches]
  exact MeasurableSet.iInter fun k => measurableSet_reaches ι k

/-- **Zero–one law for random satellite chains.** For independent windows with laws `ν n`, the
probability that the nest of copies shrinks is `0` or `1`. -/
theorem shrinking_measure_zero_or_one
    (hinj : ∀ s : S, Function.Injective fun x : X => ι s • x)
    (ν : ℕ → Measure S) [∀ n, IsProbabilityMeasure (ν n)] :
    Measure.infinitePi ν (Shrinking (S := S) ι X) = 0 ∨
      Measure.infinitePi ν (Shrinking (S := S) ι X) = 1 := by
  set s : ℕ → MeasurableSpace (ℕ → S) := fun n =>
    MeasurableSpace.comap (fun a : ℕ → S => a n) inferInstance with hs
  have hindep : iIndep s (Measure.infinitePi ν) :=
    (iIndepFun_infinitePi (P := ν) (X := fun _ x => x) fun _ => measurable_id).iIndep
  refine measure_zero_or_one_of_measurableSet_limsup_atTop (s := s)
    (fun n => (measurable_pi_apply n).comap_le) hindep ?_
  rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
  intro n
  have hmeas : @Measurable _ _ (⨆ i ≥ n, s i) _ (fun (a : ℕ → S) i => a (n + i)) := by
    refine @measurable_pi_lambda _ _ _ (⨆ i ≥ n, s i) _ _ fun i => ?_
    refine Measurable.of_comap_le ?_
    exact le_iSup₂ (f := fun j (_ : j ≥ n) => s j) (n + i) (Nat.le_add_right n i)
  have heq : Shrinking (S := S) ι X =
      (fun (a : ℕ → S) i => a (n + i)) ⁻¹' Shrinking (S := S) ι X :=
    Set.ext fun a => shrinking_drop_iff ι hinj n a
  rw [heq]
  exact hmeas (measurableSet_shrinking ι)

end Random

end FastChain

end

end MLC.Research
