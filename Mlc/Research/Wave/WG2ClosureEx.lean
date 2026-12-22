import Mlc.Research.Wave.WG2Closure
/-!
# Every hypothesis of the closure by a cluster point is needed; shift-closed families

`WG2Closure.lean` proves that compactness of the parameter space, the lower semicontinuity (S) of the
widths of each fixed level on the prefix classes, the approximants (A) and the rigidity (R) of the
members with a priori bounds give the absolute bound `K` for every tower. This module shows that
none of them can be dropped, by examples where the other hypotheses hold and the conclusion fails,
and proves the lemma on shift-closed families that locates the circularity of an induction on the
level.

* `not_rigid_necessary` (rigidity, on `Bool`): one prefix class contains a bounded and an
  unbounded tower.
* `lsc_necessary` (semicontinuity, on the Cantor space `ℕ → Bool`): the degeneration of the limit
  point exceeds the degenerations of its approximants. For the quadratic-like degeneration
  `1 / mod(V ∖ K_f)` this is the discontinuity of the filled Julia set at parabolic parameters
  (the limit of filled Julia sets can be smaller than the filled Julia set of the limit parameter).
* `compact_necessary` (compactness, on the discrete space `ℕ ⊕ Unit`): the approximants escape to
  infinity.
* `closure_instance`: an instance where all four hypotheses hold, so that the theorem is not
  vacuous.
* `uniform_aPrioriBounds_iff_level_zero`: for a family of towers closed under the shift (the
  renormalization), a uniform bound of the first level is the same as uniform a priori bounds. An
  induction on the level that starts at the first level assumes the conclusion.
-/

namespace MLC.Research.WG2

open Set Filter Topology

noncomputable section

/-! ### The families closed under the shift -/

/-- For a set of towers closed under the shift (the renormalization), uniform a priori bounds are
equivalent to a uniform bound of the degeneration of the first level. -/
theorem uniform_aPrioriBounds_iff_level_zero (𝒯 : Set WidthTower)
    (hcl : ∀ T ∈ 𝒯, ∀ n, T.shift n ∈ 𝒯) :
    (∃ S : ℝ, ∀ T ∈ 𝒯, ∀ n, T.width n ≤ S) ↔ ∃ S : ℝ, ∀ T ∈ 𝒯, T.width 0 ≤ S := by
  constructor
  · rintro ⟨S, h⟩
    exact ⟨S, fun T hT => h T hT 0⟩
  · rintro ⟨S, h⟩
    refine ⟨S, fun T hT n => ?_⟩
    have := h (T.shift n) (hcl T hT n)
    simpa using this

/-- In a shift-closed family with a uniform bound of the first level, the forward doubling at `K`
bounds every degeneration of every tower by `K`. The qualitative finiteness is the uniform bound
of the first level, which is the conclusion in disguise. -/
theorem lt_of_shiftClosed_doubling (𝒯 : Set WidthTower) (hcl : ∀ T ∈ 𝒯, ∀ n, T.shift n ∈ 𝒯)
    {S K : ℝ} (hK : 0 < K) (h0 : ∀ T ∈ 𝒯, T.width 0 ≤ S)
    (hd : ∀ T ∈ 𝒯, ForwardDoubling T.width K) : ∀ T ∈ 𝒯, ∀ m, T.width m < K := by
  obtain ⟨S', hS'⟩ := (uniform_aPrioriBounds_iff_level_zero 𝒯 hcl).2 ⟨S, h0⟩
  exact fun T hT => lt_of_forwardDoubling hK ⟨S', hS' T hT⟩ (hd T hT)

/-! ### Rigidity is needed -/

/-- The prefix system on `Bool` with one class of every depth, the tower of constant degeneration
`1` at `true` and the tower of degenerations `2 ^ k` at `false`. -/
def boolSystem : PrefixSystem Bool where
  tow := fun b => if b = true then constTower 1 one_pos else doublingTower
  same := fun _ _ _ => True
  refl := fun _ _ => trivial
  symm := fun _ _ _ _ => trivial
  trans := fun _ _ _ _ _ _ => trivial
  mono := fun _ _ _ _ => trivial
  isClosed := fun _ _ => by simp
  rel_eq := fun _ x y _ k _ => by cases x <;> cases y <;> simp [constTower, doublingTower]
  kind_eq := fun _ x y _ k _ => by cases x <;> cases y <;> simp [constTower, doublingTower]

/-- **(R) cannot be dropped.** In `boolSystem` the semicontinuity and the approximants hold, the
member `true` has a priori bounds and the same prefix classes as the unbounded member `false`, and
the absolute bound `2` fails at `false`. -/
theorem not_rigid_necessary :
    boolSystem.LscWidths ∧ boolSystem.Approximable 2 ∧ ¬ boolSystem.RigidBounded ∧
      ¬ ∀ x k, (boolSystem.tow x).width k ≤ 2 := by
  have hT : ∀ k, (boolSystem.tow true).width k = 1 := fun k => by simp [boolSystem, constTower]
  have hF : ∀ k, (boolSystem.tow false).width k = 2 ^ k := fun k => by
    simp [boolSystem, doublingTower]
  refine ⟨fun x k => (continuous_of_discreteTopology.lowerSemicontinuous).lowerSemicontinuousOn _,
    fun x n => ⟨true, trivial, ⟨1, fun k => (hT k).le⟩, fun m hm => ?_⟩, ?_, ?_⟩
  · rw [hT] at hm
    norm_num at hm
  · intro h
    have := h true ⟨1, fun k => (hT k).le⟩ false (fun _ => trivial)
    exact Bool.false_ne_true this
  · intro h
    have := h false 2
    rw [hF] at this
    norm_num at this

/-! ### Lower semicontinuity is needed -/

/-- The prefix system on the Cantor space `ℕ → Bool`: two sequences have the same first `n` levels
when they agree on the first `n` coordinates; the tower of `x` has the constant degeneration
`a x`. The prefix classes shrink to points. -/
def cantorSystem (a : (ℕ → Bool) → ℝ) (ha : ∀ x, 0 < a x) : PrefixSystem (ℕ → Bool) where
  tow := fun x => constTower (a x) (ha x)
  same := fun n x y => ∀ i < n, x i = y i
  refl := fun _ _ _ _ => rfl
  symm := fun _ _ _ h i hi => (h i hi).symm
  trans := fun _ _ _ _ h1 h2 i hi => (h1 i hi).trans (h2 i hi)
  mono := fun _ _ _ h i hi => h i (Nat.lt_succ_of_lt hi)
  isClosed := fun n x => by
    have : {y : ℕ → Bool | ∀ i < n, x i = y i} =
        ⋂ i ∈ ({i | i < n} : Set ℕ), {y | x i = y i} := by
      ext y
      simp
    rw [this]
    exact isClosed_biInter fun i _ => isClosed_eq continuous_const (continuous_apply i)
  rel_eq := fun _ _ _ _ _ _ => rfl
  kind_eq := fun _ _ _ _ _ _ => rfl

/-- The prefix classes of the Cantor system are rigid: the members of all prefix classes of `y`
are equal to `y`. -/
theorem cantorSystem_rigid (a : (ℕ → Bool) → ℝ) (ha : ∀ x, 0 < a x) :
    (cantorSystem a ha).RigidBounded := fun _ _ _ hz =>
  funext fun i => (hz (i + 1) i (Nat.lt_succ_self i)).symm

open Classical in
/-- The degeneration `3` at the sequence `false, false, …` and `1` elsewhere. -/
def spikeAt : (ℕ → Bool) → ℝ := fun x => if x = (fun _ => false) then 3 else 1

theorem spikeAt_pos (x : ℕ → Bool) : 0 < spikeAt x := by
  unfold spikeAt
  split_ifs <;> norm_num

/-- **(S) cannot be dropped.** In the Cantor system with the degeneration `3` at the limit point
`false, false, …` and `1` elsewhere, every prefix class contains a bounded tower with the forward
doubling at `2` (a sequence that is `true` from the level `n` on), the members are rigid, and the
degeneration of the limit exceeds the bound `2`. By `aPrioriBounds_of_closure` the semicontinuity
must fail, and it does. -/
theorem lsc_necessary :
    ∃ S : PrefixSystem (ℕ → Bool), S.Approximable 2 ∧ S.RigidBounded ∧
      ¬ (∀ x k, (S.tow x).width k ≤ 2) ∧ ¬ S.LscWidths := by
  set S := cantorSystem spikeAt spikeAt_pos with hSdef
  have hA : S.Approximable 2 := by
    intro x n
    set y : ℕ → Bool := fun i => if i < n then x i else true with hy
    have hne : y ≠ (fun _ => false) := fun h => by
      have := congrFun h n
      simp [hy] at this
    have h1 : spikeAt y = 1 := by
      unfold spikeAt
      rw [ite_eq_right hne]
    refine ⟨y, fun i hi => by simp [hy, hi], ⟨1, fun k => ?_⟩, fun m hm => ?_⟩
    · show spikeAt y ≤ 1
      rw [h1]
    · exfalso
      have hm' : 2 ≤ spikeAt y := hm
      rw [h1] at hm'
      norm_num at hm'
  have hR : S.RigidBounded := cantorSystem_rigid spikeAt spikeAt_pos
  have hconcl : ¬ (∀ x k, (S.tow x).width k ≤ 2) := by
    intro h
    have := h (fun _ => false) 0
    have h3 : spikeAt (fun _ => false) = 3 := by
      unfold spikeAt
      rw [ite_eq_left rfl]
    have h4 : (S.tow (fun _ => false)).width 0 = spikeAt (fun _ => false) := rfl
    rw [h4, h3] at this
    norm_num at this
  exact ⟨S, hA, hR, hconcl, fun hS => hconcl (S.aPrioriBounds_of_closure hS (by norm_num) hA hR)⟩

/-- An instance where all the hypotheses of the closure hold, so that the theorem is not vacuous:
the Cantor system with the constant degeneration `1`. -/
theorem closure_instance :
    ∀ x k, ((cantorSystem (fun _ => 1) fun _ => one_pos).tow x).width k ≤ 2 := by
  set S := cantorSystem (fun _ => 1) fun _ => one_pos with hS
  have hlsc : S.LscWidths := fun x k => by
    have : LowerSemicontinuous fun _ : ℕ → Bool => (1 : ℝ) := lowerSemicontinuous_const
    exact this.lowerSemicontinuousOn _
  have hA : S.Approximable 2 := fun x n =>
    ⟨x, S.refl n x, ⟨1, fun _ => le_rfl⟩, fun m hm => absurd hm (by norm_num [S, cantorSystem,
      constTower])⟩
  exact S.aPrioriBounds_of_closure hlsc (by norm_num) hA (cantorSystem_rigid _ _)

/-! ### Compactness is needed -/

/-- The condition "the index is at least `n`" on `ℕ ⊕ Unit`: true at the extra point. -/
def tailBig (n : ℕ) : ℕ ⊕ Unit → Prop
  | Sum.inl k => n ≤ k
  | Sum.inr _ => True

theorem tailBig_mono {n : ℕ} {x : ℕ ⊕ Unit} (h : tailBig (n + 1) x) : tailBig n x := by
  cases x with
  | inl k => exact le_trans (Nat.le_succ n) h
  | inr _ => trivial

/-- The prefix system on the discrete space `ℕ ⊕ Unit`: the class of the extra point `∞` at depth
`n` is `{∞} ∪ {k ≥ n}`, the other classes are points. The degeneration is `3` at `∞` and `1` at the
integers. -/
def tailSystem : PrefixSystem (ℕ ⊕ Unit) where
  tow := fun x => match x with
    | Sum.inl _ => constTower 1 one_pos
    | Sum.inr _ => constTower 3 (by norm_num)
  same := fun n x y => x = y ∨ (tailBig n x ∧ tailBig n y)
  refl := fun _ _ => Or.inl rfl
  symm := fun _ _ _ h => h.elim (fun e => Or.inl e.symm) fun ⟨a, b⟩ => Or.inr ⟨b, a⟩
  trans := fun _ x y z h1 h2 => by
    rcases h1 with e1 | ⟨a1, b1⟩ <;> rcases h2 with e2 | ⟨a2, b2⟩
    · exact Or.inl (e1.trans e2)
    · subst e1
      exact Or.inr ⟨a2, b2⟩
    · subst e2
      exact Or.inr ⟨a1, b1⟩
    · exact Or.inr ⟨a1, b2⟩
  mono := fun _ _ _ h => h.elim Or.inl fun ⟨a, b⟩ => Or.inr ⟨tailBig_mono a, tailBig_mono b⟩
  isClosed := fun _ _ => isClosed_discrete _
  rel_eq := fun _ x y _ _ _ => by cases x <;> cases y <;> rfl
  kind_eq := fun _ x y _ _ _ => by cases x <;> cases y <;> rfl

/-- **Compactness cannot be dropped.** In the tail system the semicontinuity (the space is
discrete), the approximants (the integers `k ≥ n` in the class of `∞`) and the rigidity hold, and
the degeneration `3` at `∞` exceeds `2`: the approximants escape to infinity. -/
theorem compact_necessary :
    tailSystem.LscWidths ∧ tailSystem.Approximable 2 ∧ tailSystem.RigidBounded ∧
      ¬ ∀ x k, (tailSystem.tow x).width k ≤ 2 := by
  refine ⟨fun x k => (continuous_of_discreteTopology.lowerSemicontinuous).lowerSemicontinuousOn _,
    ?_, ?_, ?_⟩
  · intro x n
    cases x with
    | inl k =>
      refine ⟨Sum.inl k, Or.inl rfl, ⟨1, fun _ => le_rfl⟩, fun m hm => ?_⟩
      exfalso
      change (2 : ℝ) ≤ 1 at hm
      norm_num at hm
    | inr u =>
      refine ⟨Sum.inl n, Or.inr ⟨trivial, le_rfl⟩, ⟨1, fun _ => le_rfl⟩, fun m hm => ?_⟩
      exfalso
      change (2 : ℝ) ≤ 1 at hm
      norm_num at hm
  · intro y _ z hz
    cases y with
    | inl k =>
      rcases hz (k + 1) with e | ⟨a, -⟩
      · exact e.symm
      · exact absurd a (by simp [tailBig])
    | inr u =>
      cases z with
      | inl j =>
        rcases hz (j + 1) with e | ⟨-, b⟩
        · exact absurd e (by simp)
        · exact absurd b (by simp [tailBig])
      | inr v =>
        cases u
        cases v
        rfl
  · intro h
    have := h (Sum.inr ()) 0
    change (3 : ℝ) ≤ 2 at this
    norm_num at this

end

end MLC.Research.WG2
