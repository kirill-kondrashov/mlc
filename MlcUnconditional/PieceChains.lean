import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The chain of the pieces of a path

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Sections 10 and 11. No code of Kurik, no result of Jaswal.

A path `γ : [0, 1] → X` starts and ends on the islands `I c`, finitely many disjoint closed sets. The islands cut it into pieces, perhaps infinitely many. Some of the pieces are called *essential*; the others return to the island where they start, and the essential ones have a definite length in time.

* `Chain γ I N z a b l`: `l` is a list of essential pieces `(s, u)`, one after the other after the time `z`; the first starts at the island `a`, each starts at the island where the one before ends, and the last ends at `b`.
* **`exists_chain`**: the essential pieces of `γ` form such a list from `γ 0` to `γ 1`.
* `Chain.pairwise`: their open time intervals are disjoint and in their order.
-/

open Set Filter Topology

namespace MLC.Waves

variable {X κ : Type*} {γ : ℝ → X} {I : κ → Set X} {N : ℝ → ℝ → Prop}

/-- Essential pieces one after the other. -/
inductive Chain (γ : ℝ → X) (I : κ → Set X) (N : ℝ → ℝ → Prop) : ℝ → κ → κ → List (ℝ × ℝ) → Prop
  | nil (z : ℝ) (a : κ) : Chain γ I N z a a []
  | cons {z s u : ℝ} {a a' b : κ} {l : List (ℝ × ℝ)} : z ≤ s → s < u → u ≤ 1 → γ s ∈ I a → γ u ∈ I a' → (∀ t ∈ Ioo s u, γ t ∉ ⋃ c, I c) → N s u → Chain γ I N u a' b l → Chain γ I N z a b ((s, u) :: l)

lemma Chain.mono {z z' : ℝ} {a b : κ} {l : List (ℝ × ℝ)} (h : Chain γ I N z a b l) (hz : z' ≤ z) : Chain γ I N z' a b l := by
  cases h with
  | nil => exact .nil _ _
  | cons h1 h2 h3 h4 h5 h6 h7 h8 => exact .cons (hz.trans h1) h2 h3 h4 h5 h6 h7 h8

/-- A weaker property of the pieces. -/
lemma Chain.imp {N' : ℝ → ℝ → Prop} (hN : ∀ s u, N s u → N' s u) {z : ℝ} {a b : κ} {l : List (ℝ × ℝ)} (h : Chain γ I N z a b l) : Chain γ I N' z a b l := by
  induction h with
  | nil => exact .nil _ _
  | cons h1 h2 h3 h4 h5 h6 h7 _ ih => exact .cons h1 h2 h3 h4 h5 h6 (hN _ _ h7) ih

lemma Chain.le {z : ℝ} {a b : κ} {l : List (ℝ × ℝ)} (h : Chain γ I N z a b l) : ∀ x ∈ l, z ≤ x.1 := by
  induction h with
  | nil => simp
  | cons h1 h2 _ _ _ _ _ _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact (h1.trans h2.le).trans (ih x hx)

/-- The pieces are in the order of time. -/
lemma Chain.pairwise {z : ℝ} {a b : κ} {l : List (ℝ × ℝ)} (h : Chain γ I N z a b l) : l.Pairwise fun x y => x.2 ≤ y.1 := by
  induction h with
  | nil => exact .nil
  | cons _ _ _ _ _ _ _ h ih => exact .cons (fun y hy => h.le y hy) ih

/-- **The essential pieces of a path form a chain.** -/
theorem exists_chain [TopologicalSpace X] [Finite κ] (hγ : ContinuousOn γ (Icc 0 1)) (hI : ∀ c, IsClosed (I c)) (hd : ∀ c c', c ≠ c' → Disjoint (I c) (I c')) {b : κ} (h1 : γ 1 ∈ I b)
    (hN : ∀ s u c c', 0 ≤ s → s < u → u ≤ 1 → γ s ∈ I c → γ u ∈ I c' → (∀ t ∈ Ioo s u, γ t ∉ ⋃ c, I c) → ¬ N s u → c = c')
    {η : ℝ} (hη : 0 < η) (hNη : ∀ s u, 0 ≤ s → s < u → u ≤ 1 → N s u → η ≤ u - s) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) {a : κ} (ha : γ z ∈ I a) : ∃ l, Chain γ I N z a b l := by
  classical
  -- induction over the time that is left
  suffices H : ∀ n : ℕ, ∀ z ∈ Icc (0 : ℝ) 1, 1 - z < n * η → ∀ a, γ z ∈ I a → ∃ l, Chain γ I N z a b l by
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 - z) / η)
    exact H n z hz ((div_lt_iff₀ hη).1 hn) a ha
  intro n
  induction n with
  | zero => intro z hz h; simp at h; linarith [hz.2]
  | succ n ih =>
    intro z hz hzn a ha
    have huniq : ∀ {t c c'}, γ t ∈ I c → γ t ∈ I c' → c = c' := fun {t c c'} h h' => by by_contra hne; exact disjoint_left.1 (hd c c' hne) h h'
    set U := ⋃ c, I c with hU
    have hUc : IsClosed U := isClosed_iUnion_of_finite hI
    set Z : Set ℝ := Icc z 1 ∩ γ ⁻¹' U with hZ
    have hsub : Icc z 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hz.1
    have hZc : IsClosed Z := (hγ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc hUc
    -- the last time such that all visits before are visits of `I a`
    set W : Set ℝ := {w | w ∈ Icc z 1 ∧ γ w ∈ I a ∧ ∀ t ∈ Z, t ≤ w → γ t ∈ I a} with hW
    have hzW : z ∈ W := ⟨⟨le_rfl, hz.2⟩, ha, fun t ht h => by rw [le_antisymm h ht.1.1]; exact ha⟩
    have hWb : BddAbove W := ⟨1, fun w hw => hw.1.2⟩
    set w := sSup W with hw
    have hw0 : z ≤ w := le_csSup hWb hzW
    have hw1 : w ≤ 1 := csSup_le ⟨z, hzW⟩ fun x hx => hx.1.2
    have hwI : γ w ∈ I a := by
      have hWs : W ⊆ Icc z 1 ∩ γ ⁻¹' I a := fun x hx => ⟨hx.1, hx.2.1⟩
      have hcl : w ∈ closure (Icc z 1 ∩ γ ⁻¹' I a) := closure_mono hWs (csSup_mem_closure ⟨z, hzW⟩ hWb)
      rw [((hγ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (hI a)).closure_eq] at hcl
      exact hcl.2
    have hwW : w ∈ W := ⟨⟨hw0, hw1⟩, hwI, fun t ht htw => by
      rcases eq_or_lt_of_le htw with h | h
      · rw [h]; exact hwI
      · obtain ⟨x, hx, htx⟩ := exists_lt_of_lt_csSup ⟨z, hzW⟩ h
        exact hx.2.2 t ht htx.le⟩
    rcases eq_or_lt_of_le hw1 with h | hwlt
    · -- no essential piece is left
      rw [h] at hwI
      rw [huniq hwI h1]; exact ⟨[], .nil _ _⟩
    -- the next visit
    set Z' : Set ℝ := Z ∩ Ioi w with hZ'
    have h1Z : (1 : ℝ) ∈ Z' := ⟨⟨⟨hz.2, le_rfl⟩, mem_iUnion.2 ⟨b, h1⟩⟩, hwlt⟩
    have hZ'b : BddBelow Z' := ⟨w, fun x hx => le_of_lt hx.2⟩
    set u := sInf Z' with hu
    have hwu : w ≤ u := le_csInf ⟨1, h1Z⟩ fun x hx => le_of_lt hx.2
    have hu1 : u ≤ 1 := csInf_le hZ'b h1Z
    -- near `w` there are only visits of `I a`
    obtain ⟨δ, hδ, hnear⟩ : ∃ δ > 0, ∀ t ∈ Z, dist t w < δ → γ t ∈ I a := by
      have hO : IsOpen (⋃ c ∈ {c | c ≠ a}, I c)ᶜ := ((Set.toFinite {c | c ≠ a}).isClosed_biUnion fun c _ => hI c).isOpen_compl
      have hwO : γ w ∈ (⋃ c ∈ {c | c ≠ a}, I c)ᶜ := fun h => by
        obtain ⟨c, hc, h'⟩ := mem_iUnion₂.1 h; exact hc (huniq h' hwI)
      have h2 := (hγ w (hsub ⟨hw0, hw1⟩)).eventually (hO.mem_nhds hwO)
      obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
      refine ⟨δ, hδ, fun t ht hd => ?_⟩
      have h4 : γ t ∈ (⋃ c ∈ {c | c ≠ a}, I c)ᶜ := h3 ⟨hd, hsub ht.1⟩
      obtain ⟨c, hc⟩ := mem_iUnion.1 ht.2
      by_cases hca : c = a
      · exact hca ▸ hc
      · exact absurd (mem_iUnion₂.2 ⟨c, hca, hc⟩) h4
    -- a later time in `W` is impossible
    have hno : ∀ t ∈ Z, w < t → (∀ x ∈ Z, x ≤ t → γ x ∈ I a) → False := fun t ht hwt h => absurd (le_csSup hWb (show t ∈ W from ⟨ht.1, h t ht le_rfl, h⟩)) (not_le.2 hwt)
    have hwu' : w < u := by
      refine lt_of_le_of_ne hwu fun e => ?_
      -- visits accumulate at `w` from the right
      obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt ⟨1, h1Z⟩ (show sInf Z' < w + δ by rw [← hu, ← e]; linarith)
      refine hno t ht.1 ht.2 fun x hx hxt => ?_
      rcases le_or_gt x w with h | h
      · exact hwW.2.2 x hx h
      · exact hnear x hx (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 h)]; linarith)
    have huZ : u ∈ Z := by
      have hcl : u ∈ closure Z := closure_mono inter_subset_left (csInf_mem_closure ⟨1, h1Z⟩ hZ'b)
      rwa [hZc.closure_eq] at hcl
    have hgap : ∀ t ∈ Ioo w u, γ t ∉ U := fun t ht h => absurd (csInf_le hZ'b (show t ∈ Z' from ⟨⟨⟨hw0.trans ht.1.le, ht.2.le.trans hu1⟩, h⟩, ht.1⟩)) (not_le.2 ht.2)
    obtain ⟨a', ha'⟩ := mem_iUnion.1 huZ.2
    have hw00 : 0 ≤ w := hz.1.trans hw0
    have hess : N w u := by
      by_contra hn
      have e := hN w u a a' hw00 hwu' hu1 hwI ha' hgap hn
      refine hno u huZ hwu' fun x hx hxu => ?_
      rcases le_or_gt x w with h | h
      · exact hwW.2.2 x hx h
      · rcases eq_or_lt_of_le hxu with h' | h'
        · rw [h', e]; exact ha'
        · exact absurd hx.2 (hgap x ⟨h, h'⟩)
    have hlen := hNη w u hw00 hwu' hu1 hess
    obtain ⟨l, hl⟩ := ih u ⟨hw00.trans hwu, hu1⟩ (by push_cast at hzn; linarith) a' ha'
    exact ⟨_, .cons hw0 hwu' hu1 hwI ha' hgap hess hl⟩

end MLC.Waves
